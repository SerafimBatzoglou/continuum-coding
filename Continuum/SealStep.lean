module

public import Continuum.TreeForcing

/-! # One step in sealing a product

Work with names for the members of an indexed antichain. For a given
tuple of paths we either rule out every compatible decision, or continue
the paths through one. In either case at most one index can remain along
the paths. This avoids passing to a maximal antichain or synchronizing
the heights of different coordinates.
-/

@[expose] public section
noncomputable section
namespace Continuum.Sealing
open Cardinal Set Stem

variable {θ ρ : Cardinal.{0}} {I U : Type} {A : Arithmetic θ ρ}
  {u : Set I} {p₀ : J A I}

abbrev Label (θ : Cardinal.{0}) := Index θ × Index θ

theorem schedule (A : Arithmetic θ ρ) (size : #U < θ) :
    ∃ f : Index θ → U → Label θ,
      ∀ g, ∃ t, f t = g ∧ ∀ i, (g i).1 < t := by
  have inf := A.reg.aleph0_le
  have card : #(Label θ) = θ := by
    unfold Label Index
    simp only [mk_prod,mk_ord_toType,lift_id,mul_eq_self inf]
  have bound : #((U → Label θ) × Index θ) ≤ #(Index θ) := by
    rw [mk_prod,lift_id,lift_id,mk_arrow,lift_id,lift_id,card,
      show #(Index θ) = θ from mk_ord_toType _]
    exact (mul_le_mul' (A.pow _ size) le_rfl).trans_eq (mul_eq_self inf)
  obtain ⟨e⟩ := (le_def _ _).mp bound
  obtain ⟨o⟩ := Index.nonempty inf
  let f := Function.extend e Prod.fst (fun _ _ => (o,o))
  refine ⟨f,fun g => ?_⟩
  let s := range fun i => (g i).1
  have nc : ¬IsCofinal s := by
    intro h
    have le := (Order.cof_le h).trans mk_range_le
    unfold Index at le
    rw [Ordinal.cof_toType,A.reg.cof_ord] at le
    exact size.not_ge le
  unfold IsCofinal at nc
  push Not at nc
  obtain ⟨a,ha⟩ := nc
  have ex : ∃ b, a ≤ e (g,b) := by
    by_contra! lt
    let v : Index θ → Iio a := fun b => ⟨e (g,b),lt b⟩
    have inj : Function.Injective v := fun _ _ eq =>
      congrArg Prod.snd (e.injective (congrArg Subtype.val eq))
    exact (Index.small a).not_ge ((mk_ord_toType _).ge.trans (mk_le_of_injective inj))
  obtain ⟨b,hb⟩ := ex
  exact ⟨_,e.injective.extend_apply _ _ (g,b),fun i =>
    (ha _ (mem_range_self i)).trans_le hb⟩

theorem common {a : Approx θ ρ} {s t : Stem ρ}
    (hs : s ∈ a.body) (ht : t ∈ a.body) (comp : Compatible s t) :
    ∃ z ∈ a.body, z ≤ s ∧ z ≤ t := by
  obtain ⟨z,h,k⟩ := comp
  rcases le_total s.ht t.ht with l|l
  · exact ⟨t,ht,h.2.compare k.2 l,le_rfl⟩
  · exact ⟨s,hs,le_rfl,k.2.compare h.2 l⟩

def Present (u : Set I) (p : J A I) (x : u → Stem ρ) :=
  ∀ i, x i ∈ (p.val i.val).body

structure Decisions (u : Set I) (p₀ : J A I) where
  D : Index ρ → (u → Stem ρ) → J A I → Prop
  dense : ∀ j p, p ≤ p₀ → ∃ q ≤ p, ∃ x, D j x q
  present : ∀ {j x p}, D j x p → Present u p x
  conflict : ∀ {j k x y p q}, D j x p → D k y q → Compatible p q → Compatible x y → j = k

namespace Decisions

variable (B : Decisions u p₀)

def Restricts (p : J A I) (x : u → Stem ρ) (k : Index ρ) :=
  ∀ j y q, q ≤ p → B.D j y q → Compatible y x → j = k

theorem step (p : J A I) (x : u → Stem ρ) (hx : Present u p x) :
    ∃ q ≤ p, ∃ z ≤ x, Present u q z ∧ ∃ k, B.Restricts q z k := by
  by_cases ex : ∃ k y q, q ≤ p ∧ B.D k y q ∧ Compatible y x
  · obtain ⟨k,y,q,l,d,w,wy,wx⟩ := ex
    choose z m a b using fun i => common (B.present d i) (Approx.keeps (l _) (hx i))
      ⟨w i,wy i,wx i⟩
    refine ⟨q,l,z,b,m,k,?_⟩
    rintro j v r le e ⟨t,tv,tz⟩
    exact B.conflict e d ⟨r,le_rfl,le⟩ ⟨t,tv,tz.trans a⟩
  · obtain ⟨o⟩ := Index.nonempty A.high.unct.le
    exact ⟨p,le_rfl,x,le_rfl,hx,o,fun j y q l d h => (ex ⟨j,y,q,l,d,h⟩).elim⟩

end Decisions

/-- At stage t, labels introduced at t cover the whole approximation. -/
structure Track (u : Set I) (A : Arithmetic θ ρ) where
  p : J A I
  node : u → Label θ → Stem ρ
  mem : ∀ i l, node i l ∈ (p.val i.val).body
  high : ∀ i l, (node i l).ht = (p.val i.val).height

namespace Track

def Covers (r : Track u A) (t : Index θ) :=
  ∀ i : u, ∀ s ∈ (r.p.val i.val).body, ∃ b, r.node i (t,b) ≤ s

def Continues (r s : Track u A) (t : Index θ) :=
  r.p ≤ s.p ∧ ∀ i l, l.1 ≤ t → r.node i l ≤ s.node i l

def Good (B : Decisions u p₀) (f : Index θ → u → Label θ) (t : Index θ) (r : Track u A) :=
  r.p ≤ p₀ ∧ r.Covers t ∧ ∃ k, (∀ i, (f t i).1 < t) →
    B.Restricts r.p (fun i => r.node i (f t i)) k

theorem enumerate (a : Approx θ ρ) :
    ∃ v : Index θ → Stem ρ, (∀ b, v b ∈ a.body) ∧ (∀ b, (v b).ht = a.height) ∧
      ∀ s ∈ a.body, ∃ b, v b ≤ s := by
  obtain ⟨e⟩ := (le_def _ _).mp (a.size.trans_eq (mk_ord_toType _).symm)
  obtain ⟨x,hx⟩ := a.inhabited
  let g := Function.extend e id (fun _ => (⟨x,hx⟩ : a.top))
  refine ⟨fun b => cut (g b).val a.height,fun b => Approx.project (g b).property le_rfl,
    fun _ => rfl,?_⟩
  rintro s ⟨l,y,hy,h⟩
  let v : a.top := ⟨y,hy⟩
  have eq : g (e v) = v := e.injective.extend_apply _ _ _
  exact ⟨e v,by dsimp only; rw [eq]; exact h.above l⟩

/-- First continue every previously introduced label through a lower
bound. There are fewer than θ constraints on each path. -/
def History (p₀ : J A I) (t : Index θ) (x : Iio t → Track u A) :=
  (∀ j, (x j).p ≤ p₀) ∧ ∀ j k, j < k → (x k).Continues (x j) j.val

theorem start (t : Index θ) (x : Iio t → Track u A) (hist : History p₀ t x) :
    ∃ p ≤ p₀, (∀ j, p ≤ (x j).p) ∧ ∃ y : u → Label θ → Stem ρ,
      (∀ i l, y i l ∈ (p.val i.val).body) ∧
      ∀ j i l, l.1 ≤ j.val → y i l ≤ (x j).node i l := by
  have ex : ∃ p ≤ p₀, ∀ j, p ≤ (x j).p := by
    cases isEmpty_or_nonempty ↥(Iio t) with
    | inl _ => exact ⟨p₀,le_rfl,fun j => isEmptyElim j⟩
    | inr n =>
      have anti : Antitone (fun j => (x j).p) := by
        intro j k l
        rcases l.eq_or_lt with rfl|h
        · exact le_rfl
        · exact (hist.2 _ _ h).1
      obtain ⟨p,h⟩ := J.lower _ ((Index.small t).trans A.lt) anti.directed_ge
      obtain ⟨j⟩ := n
      exact ⟨p,(h j).trans (hist.1 j),h⟩
  obtain ⟨p,le,h⟩ := ex
  have one (i : u) (l : Label θ) :
      ∃ s ∈ (p.val i.val).body, ∀ j, l.1 ≤ j.val → s ≤ (x j).node i l := by
    let v := {j : Iio t | l.1 ≤ j.val}
    let a (j : v) := (x j.val).node i l
    have sz : #(range a) < θ :=
      mk_range_le.trans_lt ((mk_set_le v).trans_lt (Index.small t))
    have ch : Chain (range a) := by
      rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ eq
      rcases lt_trichotomy j.val k.val with lt|e|lt
      · exact (hist.2 _ _ lt).2 _ _ j.property
      · rw [Subtype.ext e]
      · have ext : a j ≤ a k := (hist.2 _ _ lt).2 _ _ k.property
        exact (self _).compare ext.2 eq
    have sub : range a ⊆ (p.val i.val).body := by
      rintro _ ⟨j,rfl⟩
      exact Approx.keeps (h j.val i.val) ((x j.val).mem i l)
    obtain ⟨z,hz,fit⟩ := (p.val i.val).closed _ sz ch fun _ m => sub m
    refine ⟨_,Approx.project hz le_rfl,fun j hj => ?_⟩
    have m := mem_range_self (f := a) ⟨j,hj⟩
    exact (fit _ m).above (sub m).1
  choose y mem down using one
  exact ⟨p,le,h,y,mem,fun j i l => down i l j⟩

theorem advance (B : Decisions u p₀) (f : Index θ → u → Label θ)
    (t : Index θ) (x : Iio t → Track u A) (hist : History p₀ t x) :
    ∃ r, Good B f t r ∧ ∀ j, r.Continues (x j) j.val := by
  classical
  obtain ⟨p,le,h,y,mem,down⟩ := start t x hist
  obtain ⟨q,l,z,e,m,k,lock⟩ := B.step p (fun i => y i (f t i)) (fun i => mem i _)
  choose fresh fresh_mem fresh_high cov using fun i : u => enumerate (q.val i.val)
  let w (i : u) (b : Label θ) := if b = f t i then z i else y i b
  have ok (i b) : w i b ∈ (q.val i.val).body ∧ w i b ≤ y i b := by
    unfold w
    split
    · subst b; exact ⟨m i,e i⟩
    · exact ⟨Approx.keeps (l i.val) (mem i b),le_rfl⟩
  choose nextN nextM nextH nextL using fun i b => Approx.extend (ok i b).1 (ok i b).1.1 le_rfl
  let node (i) (b : Label θ) := if b.1 = t then fresh i b.2 else nextN i b
  let r : Track u A := ⟨q,node,fun i b => by
      unfold node; split
      · exact fresh_mem _ _
      · exact nextM _ _,fun i b => by
      unfold node; split
      · exact fresh_high _ _
      · exact nextH _ _⟩
  refine ⟨r,⟨l.trans le,?_,k,?_⟩,?_⟩
  · intro i s hs
    obtain ⟨b,hb⟩ := cov i s hs
    exact ⟨b,by simpa [r,node] using hb⟩
  · intro old j a v lv d comp
    obtain ⟨c,ca,cr⟩ := comp
    refine lock j a v lv d ⟨c,ca,fun i => (cr i).trans ?_⟩
    simpa [r,node,(old i).ne,w] using nextL i (f t i)
  · refine fun j => ⟨l.trans (h j),fun i b early => ?_⟩
    have ne := (early.trans_lt j.property).ne
    change node i b ≤ _
    rw [show node i b = nextN i b by simp [node,ne]]
    exact (nextL i b).trans ((ok i b).2.trans (down j i b early))

theorem run (B : Decisions u p₀) (f : Index θ → u → Label θ) :
    ∃ r : Index θ → Track u A, (∀ t, Good B f t (r t)) ∧
      ∀ j k, j < k → (r k).Continues (r j) j := by
  classical
  have ex (t : Index θ) (x : Iio t → Track u A) :
      ∃ r, History p₀ t x → Good B f t r ∧ ∀ j, r.Continues (x j) j.val := by
    by_cases h : History p₀ t x
    · obtain ⟨r,hr⟩ := advance B f t x h
      exact ⟨r,fun _ => hr⟩
    · choose a ha using fun i : u => (p₀.val i.val).inhabited
      exact ⟨⟨p₀,fun i _ => cut (a i) (p₀.val i.val).height,
        fun i _ => Approx.project (ha i) le_rfl,fun _ _ => rfl⟩,fun g => (h g).elim⟩
  choose nextR spec using ex
  let r := wellFounded_lt.fix (C := fun _ : Index θ => Track u A)
    (fun t x => nextR t (fun j => x j.val j.property))
  have eq (t) : r t = nextR t (fun j => r j.val) := WellFounded.fix_eq _ _ _
  have valid (t) : Good B f t (r t) ∧ ∀ j < t, (r t).Continues (r j) j := by
    induction t using WellFounded.induction (wellFounded_lt (α := Index θ)) with
    | h t ih =>
      have hist : History p₀ t (fun j => r j.val) := by
        exact ⟨fun j => (ih _ j.property).1.1,fun j k l => (ih _ k.property).2 _ l⟩
      rw [eq t]
      have s := spec _ _ hist
      exact ⟨s.1,fun j hj => s.2 ⟨j,hj⟩⟩
  exact ⟨r,fun t => (valid t).1,fun j k h => (valid k).2 j h⟩

end Continuum.Sealing.Track
end
