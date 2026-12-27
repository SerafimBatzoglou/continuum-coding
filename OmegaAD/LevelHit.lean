import OmegaAD.SpecPreserve

/-! Every node of the cut level, simultaneously. -/
noncomputable section
namespace OmegaAD.Tree.Roots
open Continuum
variable {P : Type} [Preorder P] {T : I → Ground} (D : Roots T)

theorem of_comparable (yes : D.Finds P true) : D.Finds P false := by
  intro p A d leg h
  by_contra no
  have lin (q : P) (l : q ≤ p) {a b x y} (u : A a x q) (v : A b y q) (ab : a < b) :
      D.edge a x b y :=
    of_not_not fun g => no ⟨q,l,a,b,ab,x,y,u,v,iff_of_false g Bool.false_ne_true⟩
  let B (c : I) (z : D.Tuple) (q : P) :=
    D.nodes c z ∧ ∃ a x b y, c = inc a ∧ A a x q ∧ A b y q ∧ c < b ∧
       D.edge a x c z ∧ ¬D.edge c z b y
  have down : Persistent B := by
    rintro c z q r l ⟨u,a,x,b,y,e,v,w,t,i,j⟩
    exact ⟨u,a,x,b,y,e,d l v,d l w,t,i,j⟩
  have high : High B p := by
    intro q l i
    obtain ⟨r,k,a,ia,x,m⟩ := h q l i
    obtain ⟨s,g,b,ab,y,n⟩ := h r (k.trans l) (inc a)
    obtain ⟨z,u,e,t⟩ := D.side (leg _ _ _ m) (leg _ _ _ n) ab
    exact ⟨s,g.trans k,_,ia.trans (inc_higher _),z,u,a,x,b,y,rfl,d g m,n,ab,e,t⟩
  obtain ⟨q,k,c,b,cb,z,w,⟨_,_,_,i,v,_,_,hi,ci,_,bad⟩,
    ⟨_,a,x,_,_,rfl,hx,_,_,xw,_⟩,e⟩ :=
    yes p B down (fun _ _ _ u => u.1) high
  obtain ⟨r,l,j,t,y,hy⟩ := h q k (max a i)
  have g := lin r (l.trans k) (d l hi) hy (max_lt_iff.mp t).2
  have f := lin r (l.trans k) (d l hx) hy (max_lt_iff.mp t).1
  have m : D.edge c z j y := by
    rcases (Pattern.below_inc.mp cb).eq_or_lt with h'|h'
    · cases h'
      rw [D.unique (e.mpr rfl) xw]
      exact f
    · exact D.trans (D.precedes (e.mpr rfl) xw h') f
  exact bad (D.precedes m g ci)

end OmegaAD.Tree.Roots

namespace OmegaAD.Spec
open Continuum Cardinal Moore.Iteration.Skolem Set OmegaAD.Tree OmegaAD.Selection
variable {T : Ground} {R : Type} [Preorder R]

theorem level_hit (u : Aux T Unit) (v : Aux T R) (K : Side R)
    (thin : ∀ a, {r | K.high r a}.Countable) (U : Request T R) (p : Cond T) (b : I) :
    ∃ q ≤ p, ∃ δ > b, ∀ r, K.high r δ → ∃ z, q ≤ z ∧ U.hit z r := by
  obtain ⟨G⟩ := U.guide K v
  let g : Rule (Tag T) := fun _ =>
    ⟨{Tag.pt p,Tag.ord b},(countable_singleton _).insert _⟩
  obtain ⟨S,H,_,h⟩ := Tag.many u (together (Tag.extra G) g) everything
  obtain ⟨a,c⟩ := closed_union.mp h
  let M := H.model
  have m : p ∈ M.pts := c [] (by simp) (Or.inl rfl)
  have d : b < M.cut := (H.initial _).mp (c [] (by simp) (Or.inr rfl))
  let F (r : R) := {z | U.hit z r}
  have works : ∀ D ∈ F '' {r | K.high r M.cut}, M.Works M.top D := by
    rintro _ ⟨r,l,rfl⟩ z hz _ k
    exact M.meeting M.top (H.additional a) hz k l
  obtain ⟨q,x,_,_,_,e⟩ := M.single m finite_empty (by simp [Room])
    ((thin M.cut).image F) works
  refine ⟨q,x,_,d,fun r i => ?_⟩
  obtain ⟨z,_,y,w⟩ := e _ (mem_image_of_mem F i)
  exact ⟨z,w,y⟩

variable {A : I → Ground} (D : Roots A)

def rank : Rank D.Cond where
  lev := Roots.Cond.level
  follows _ _ e h := Or.inr (D.edge_of_compatible (by obtain ⟨z,x,y⟩ := e; exact ⟨z,y,x⟩) h)

theorem up (r : D.Cond) (b : I) : ∃ s ≤ r, b < (rank D).lev s := by
  have l := inc_higher (max r.level b)
  obtain ⟨x,h,y⟩ := D.above_node r.belongs ((le_max_left ..).trans_lt l)
  exact ⟨⟨_,x,h⟩,Or.inr y,(le_max_right ..).trans_lt l⟩

theorem thin (cc : ChainCondition ℵ₁ D.Cond) (a : I) :
    {r | ((rank D).side cc).high r a}.Countable := by
  apply countable_coe_iff.mp
  apply Function.Injective.countable
    (f := fun x : {r | ((rank D).side cc).high r a} => x.val.tuple)
  rintro ⟨⟨b,x,_⟩,h⟩ ⟨⟨c,y,_⟩,k⟩ e
  change b = a at h
  change c = a at k
  change x = y at e
  subst b c y
  rfl

theorem tree_aux (cc : ChainCondition ℵ₁ D.Cond) (h : Sparse (T.name D.Cond)) :
    Aux T D.Cond := ⟨cc,(rank D).joint cc (up D),h⟩

def ask (F : I → D.Tuple → Cond T → Prop) : Request T D.Cond where
  hit p x := (∃ y : D.Cond, x ≤ y ∧ F y.level y.tuple p) ∨
    (∀ q ≤ p, ∀ y ≤ x, ¬F y.level y.tuple q)
  dense p x := by
    by_cases k : ∃ q ≤ p, ∃ y ≤ x, F y.level y.tuple q
    · obtain ⟨q,l,y,j,h⟩ := k
      exact ⟨q,l,y,j,Or.inl ⟨y,le_rfl,h⟩⟩
    exact ⟨p,le_rfl,x,le_rfl,Or.inr fun q l y j h => k ⟨q,l,y,j,h⟩⟩
  side := by
    rintro _ _ _ l (⟨y,j,h⟩ | k)
    · exact Or.inl ⟨y,l.trans j,h⟩
    · exact Or.inr fun q g z m => k q g z (m.trans l)

theorem comparable (u : Aux T Unit) (v : Aux T D.Cond) : D.Finds (Cond T) true := by
  intro p F d leg high
  obtain ⟨q,e,δ,l,t⟩ := level_hit u v ((rank D).side v.cc) (thin D v.cc) (ask D F) p D.height
  obtain ⟨s,j,a,k,x,m⟩ := high q e δ
  obtain ⟨y,g,h⟩ := D.lower_node (leg _ _ _ m) l k
  let z : D.Cond := ⟨δ,y,g⟩
  let w : D.Cond := ⟨a,x,leg _ _ _ m⟩
  have le : w ≤ z := Or.inr h
  obtain ⟨r,o,⟨b,f,n⟩ | no⟩ := t z rfl
  · have lt := (D.monotone f).trans_lt k
    have co : Compatible b w := ⟨w,le.trans f,le_rfl⟩
    exact ⟨s,j.trans e,_,_,lt,_,_,d (j.trans o) n,m,iff_of_true (D.edge_of_compatible co lt) rfl⟩
  exact (no s (j.trans o) w le m).elim

theorem survives (u : Aux T Unit) (v : Aux T D.Cond) : ∀ pol, D.Finds (Cond T) pol := by
  have h := comparable D u v
  rintro (_|_)
  · exact D.of_comparable h
  · exact h

end OmegaAD.Spec
