import Continuum.FamilySets

/-! # All subsets of nodes and product names in the simultaneous tree forcing -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Semantics
open Cardinal Set Value SmallName SmallName.Internal LevelTree
open BooleanTest.Game (pick_at)
open BooleanTest.Truth (join)
open FiniteHeight (base Points)
open FiniteHeight.Tower (Row Tab Tree regular choices)
open FiniteHeight.Tower.Eval (Cells checkTab)
variable {P : Type} [Preorder P] [Nonempty P] {p : P}
    {κ θ ρ : Cardinal.{0}} {m i : ℕ} {I R : Type}

open Sealing
variable {A : Arithmetic θ ρ} {Z : I → Stem ρ → Value P}

def segments (θ : Cardinal.{0}) (Z : I → Stem ρ → Value P) :=
  ⨅ i, ⨅ b, ⨆ a : Approx θ ρ, Value.const P (b ≤ a.height) ⊓
    ⨅ s, ⨅ _ : s.ht ≤ b, iffValue (Z i s) (s ∈ a.body)

def nodeList (Z : I → Stem ρ → Value P) (u : Set I)
    (f : Index ρ → u → Stem ρ → Value P) :=
  (⨅ j, ⨅ i, ⨆ x, f j i x) ⊓
    (⨅ j, ⨅ i, ⨅ x, (f j i x)ᶜ ⊔ Z i.val x)

def compatibleRows (Z : I → Stem ρ → Value P) (u : Set I)
    (f : Index ρ → u → Stem ρ → Value P) :=
  ⨆ j, ⨆ k, ⨆ _ : j ≠ k, ⨆ x : u → Stem ρ, ⨆ y : u → Stem ρ, ⨆ z : u → Stem ρ,
    Value.const P (z ≤ x ∧ z ≤ y) ⊓
      ⨅ i, f j i (x i) ⊓ (f k i (y i) ⊓ Z i.val (z i))

def sealed (θ : Cardinal.{0}) (Z : I → Stem ρ → Value P) :=
  ⨅ u : Set I, ⨅ _ : #u < θ, ((domain P (Index ρ)).ternary (domain P u) (domain P (Stem ρ))
    fun f => nodeList Z u f ⊓ (compatibleRows Z u f)ᶜ)ᶜ

omit [Nonempty P] in
theorem common_at (u : Set I) (f : Index ρ → u → Stem ρ → Value P) :
    (compatibleRows Z u f).atCond p ↔ ∀ q ≤ p, ∃ r ≤ q,
      ∃ j k, j ≠ k ∧ ∃ x y z : u → Stem ρ, z ≤ x ∧ z ≤ y ∧
        ∀ i, (f j i (x i)).atCond r ∧ (f k i (y i)).atCond r ∧ (Z i.val (z i)).atCond r := by
  constructor
  · intro h q l
    obtain ⟨a,b,j,c⟩ := (some_at ..).mp h q l
    obtain ⟨d,e,k,g⟩ := (some_at ..).mp c a le_rfl
    obtain ⟨s,t,n,m⟩ := (some_at ..).mp g d le_rfl
    obtain ⟨v,w,x,u⟩ := (some_at ..).mp m s le_rfl
    obtain ⟨o,h',y,u'⟩ := (some_at ..).mp u v le_rfl
    obtain ⟨r,i,z,lt,all⟩ := (some_at ..).mp u' o le_rfl
    exact ⟨r,i.trans (h'.trans (w.trans (t.trans (e.trans b)))),j,k,n,x,y,z,
      lt.1,lt.2,(all_at ..).mp all⟩
  · intro h
    apply Value.regular
    intro q l
    obtain ⟨r,d,j,k,n,x,y,z,v,w,all⟩ := h q l
    exact ⟨r,d,pick_at j (pick_at k (pick_at n (pick_at x (pick_at y
      (pick_at z ⟨⟨v,w⟩,(all_at ..).mpr all⟩)))))⟩

theorem trees_iff (A : Arithmetic θ ρ) :
    segments θ Z ⊓ sealed θ Z = ⊤ ↔ TreesAt A Z := by
  simp only [inf_eq_top_iff,segments,sealed,forall_top,Coordinates.ternary_eq]
  constructor
  · rintro ⟨init,cc⟩
    constructor
    · intro p i b
      have e := le_cone.mp (le_top.trans (init i b).ge :
        cone p ≤ _)
      obtain ⟨q,l,a,h,g⟩ := (some_at ..).mp e p le_rfl
      simp only [all_at,iffValue,Iteration.Final.reads_iff] at g
      exact ⟨q,l,a,h,fun r k s d => g s d r k⟩
    · intro p u h f tot ok
      have test : (nodeList Z u f).atCond p := by
        simp only [nodeList,inf_at,all_at,imp_at]
        exact ⟨tot,ok⟩
      have safe := cc u h
      rw [compl_iSup,forall_top] at safe
      have good := safe f
      rw [compl_inf,compl_compl] at good
      have z := (imp_at ..).mp (le_cone.mp (le_top.trans good.ge : cone p ≤ _)) p le_rfl test
      exact (common_at ..).mp z p le_rfl
  · intro h
    constructor
    · intro i b
      apply top_unique
      intro p _
      apply Value.regular
      intro q _
      obtain ⟨r,k,a,l,g⟩ := h.initial q i b
      refine ⟨r,k,pick_at a ⟨l,?_⟩⟩
      simp only [all_at,iffValue,Iteration.Final.reads_iff]
      exact fun s d v e => g v e s d
    · intro u size
      apply top_unique
      intro p _ q _ g
      obtain ⟨r,_,f,a,b⟩ := (some_at ..).mp g q le_rfl
      apply b r le_rfl
      apply (common_at ..).mpr
      intro s k
      have t := Value.down _ k a
      simp only [nodeList,inf_at,all_at,imp_at] at t
      exact h.product s u size f t.1 t.2



def newTrees (P : Type) [Preorder P] [Nonempty P] (m i : ℕ) :=
  let ρ := base (i+1)
  let θ := base i
  let I := FiniteHeight.Index m
  short P ρ I ⊓ (short P ρ Bool ⊓ (short P ρ (Stem ρ) ⊓
    (domain P I).binary (domain P (Stem ρ)) fun Z => segments θ Z ⊓ sealed θ Z))

theorem newTrees_of (h : NewTrees m i P) : newTrees P m i = ⊤ := by
  obtain ⟨l,A,Z,t⟩ := h
  simp only [newTrees,inf_eq_top_iff,Coordinates.binary_eq]
  refine ⟨old_of_lists l _,old_of_lists l _,old_of_lists l _,?_⟩
  exact top_unique (le_iSup_of_le Z ((trees_iff A).mpr t).ge)

theorem newTrees_read (h : newTrees Unit m i = ⊤) (low : Lower (i+1)) : NewTrees m i Unit := by
  simp only [newTrees,inf_eq_top_iff,Coordinates.binary_eq,join_top] at h
  obtain ⟨Z,t⟩ := h.2.2.2
  exact ⟨lists_unit _,arithmetic i low,Z,(trees_iff _).mp (inf_eq_top_iff.mpr t)⟩


end Continuum.Preparation.Semantics
end
