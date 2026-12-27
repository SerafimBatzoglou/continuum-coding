import SingularFromFree
import Continuum.OrdinalBound
namespace SingularProduct
open Continuum Cardinal Set LevelTree
variable {θ ρ : Cardinal.{0}} {I : Type} {T : I → LevelTree ρ}

def omitRow (B : Set I) (p : Product θ T univ) : Product θ T B :=
  ⟨p.supp ∩ B,inter_subset_right,(mk_le_mk_of_subset inter_subset_left).trans_lt p.small,p.val⟩

theorem omitLift (inf : ℵ₀ ≤ θ) (B : Set I) (p : Product θ T univ) (s : Product θ T B)
    (l : s ≤ omitRow B p) : ∃ q ≤ p, omitRow B q ≤ s := by
  classical
  have sz := (mk_union_le p.supp s.supp).trans_lt (add_lt_of_lt inf p.small s.small)
  let q : Product θ T univ := ⟨_,subset_univ _,sz,fun i =>
    if i ∈ B then s.val i else p.val i⟩
  refine ⟨q,⟨subset_union_left,?_⟩,⟨fun i hi => ⟨Or.inr hi,s.sub hi⟩,?_⟩⟩
  · intro i hi
    by_cases k : i ∈ B
    · simpa [q,k,omitRow] using l.2 i ⟨hi,k⟩
    · simp [q,k]
  · intro i hi
    simp [q,omitRow,s.sub hi]

abbrev Bits := Index Singular.K
abbrev Trees := ∀ n, Labels n → LevelTree (ht n)
abbrev All (T : Trees) := Outer T (fun _ => univ) Bits
noncomputable def project (T : Trees) (B : ∀ n, Set (Labels n)) :
    Projection (All T) (Outer T B Bits) where
  proj p := (fun n => omitRow (B n) (p.1 n),p.2)
  mono := by
    intro p q l
    refine ⟨fun n => ⟨?_,?_⟩,l.2⟩
    · exact fun _ h => ⟨(l.1 n).1 h.1,h.2⟩
    · exact fun _ h => (l.1 n).2 _ h.1
  lift := by
    intro p s l
    choose q h k using fun n => omitLift (widthInf n).le (B n) (p.1 n) (s.1 n) (l.1 n)
    exact ⟨(q,s.2),⟨h,l.2⟩,k,le_rfl⟩

section
variable {P Q : Type} [Preorder P] [Preorder Q] (π : Projection P Q)
    (side : P → Prop) (down : ∀ p q, q ≤ p → side p → side q)

def Respects (π : Projection P Q) (side X : P → Prop) :=
  ∀ p q, side p → side q → π.proj q ≤ π.proj p → X p → X q

include down in
theorem closeRespects {X : P → Prop} (h : Respects π side X) :
    Respects π side (Value.close X).atCond := by
  intro p q a b l x r k
  obtain ⟨t,d,e⟩ := π.lift p (π.proj r) ((π.mono k).trans l)
  obtain ⟨u,m,hu⟩ := x t d
  obtain ⟨v,n,hv⟩ := π.lift r (π.proj u) ((π.mono m).trans e)
  exact ⟨v,n,h u v (down _ _ (m.trans d) a) (down _ _ (n.trans k) b) hv hu⟩

include down in
theorem negRespects {X : Value P} (h : Respects π side X.atCond) :
    Respects π side (Xᶜ).atCond := by
  intro p q a b l x r k d
  obtain ⟨t,m,e⟩ := π.lift p (π.proj r) ((π.mono k).trans l)
  exact x t m (h r t (down _ _ k b) (down _ _ m a) e d)

include down in
theorem joinRespects {S : Set (Value P)} (h : ∀ X ∈ S, Respects π side X.atCond) :
    Respects π side (sSup S).atCond := by
  apply closeRespects π side down (X := fun p => ∃ X ∈ S, X.atCond p)
  rintro p q a b l ⟨X,m,d⟩
  exact ⟨X,m,h _ m _ _ a b l d⟩

/-- A branch all of whose individual node truths descend on a fixed
    side yields branch decisions over the projected poset. -/
def descendBranch (down : ∀ p q, q ≤ p → side p → side q) {L : LevelTree ρ} {p : P} (hp : side p)
    (D : BranchDecisions L p) (inv : ∀ i x, Respects π side (D.D i x)) :
    BranchDecisions L (π.proj p) where
  D i x s := ∃ q ≤ p, π.proj q = s ∧ D.D i x q
  dense := by
    intro i s l
    obtain ⟨q,k,r⟩ := π.lift p s l
    obtain ⟨t,d,x,u⟩ := D.dense i q k
    exact ⟨_,(π.mono d).trans r,x,t,d.trans k,rfl,u⟩
  level := by
    rintro i x s ⟨q,_,_,e⟩
    exact D.level e
  unique := by
    rintro i x y s t ⟨q,l,rfl,a⟩ ⟨r,k,rfl,b⟩ ⟨z,u,v⟩
    obtain ⟨w,g,d⟩ := π.lift q z u
    exact D.unique a (inv i y r w (down _ _ k hp) (down _ _ (g.trans l) hp) (d.trans v) b)
      ⟨w,g,le_rfl⟩
  coherent := by
    rintro i j x y s t lt ⟨q,l,rfl,a⟩ ⟨r,k,rfl,b⟩ ⟨z,u,v⟩
    obtain ⟨w,g,d⟩ := π.lift q z u
    exact D.coherent lt a (inv j y r w (down _ _ k hp) (down _ _ (g.trans l) hp) (d.trans v) b)
      ⟨w,g,le_rfl⟩
end
end SingularProduct
