import OmegaAD.Single

/-! Simple completeness tests, with only data visible on the collapse.
A test demands projection fulfillment at conditions stronger than its
trigger. No reference to the uncollapsed promise, or even to its
name in the collapse, is needed in the definition. -/
noncomputable section
namespace OmegaAD.Spec
open Continuum Set OmegaAD.Tree
variable {P : Type} [Preorder P] {δ : I} {T : Ground}

abbrev PathAt (δ : I) := Iio δ → ℕ

structure Local (δ : I) (P : Type) where
  edge : Iio δ → ℕ → Iio δ → ℕ → Prop
  ht : P → Iio δ
  fee : P → ℕ → ℚ

namespace Local
variable (L : Local δ P)

def Branch (x : PathAt δ) :=
  (∀ a, Label a.val (x a)) ∧ ∀ a b, a < b → L.edge a (x a) b (x b)

def atLevel (x : P) (b : PathAt δ) := b (L.ht x)

structure Parameter (L : Local δ P) where
  branches : Set (PathAt δ)
  small : branches.Countable
  legal : ∀ b ∈ branches, L.Branch b
  asks : Set (P × Req branches)
  few : asks.Countable
  distinct : ∀ t ∈ asks, ∀ w ∈ t.2, Function.Injective w.node
  projects : ∀ t ∈ asks, ∀ q ≤ t.1,
    Fulfills (Word.map (fun b : branches => L.atLevel q b.val) '' t.2) (L.fee q)

def Pass (L : Local δ P) (A : L.Parameter) (G : Set P) :=
  ∃ g : A.branches → ℚ,
    (∀ q ∈ G, ∀ b, L.fee q (L.atLevel q b.val) < g b) ∧
    ∀ t ∈ A.asks, t.1 ∈ G → Fulfills t.2 g

def blank (L : Local δ P) : L.Parameter where
  branches := ∅
  small := countable_empty
  legal _ h := h.elim
  asks := ∅
  few := countable_empty
  distinct _ h := h.elim
  projects _ h := h.elim

theorem malformed (G : Set P) : L.Pass L.blank G := by
  refine ⟨fun _ => 0,?_,?_⟩
  · exact fun _ _ b => (show b.val ∈ (∅ : Set (PathAt δ)) from b.property).elim
  · exact fun _ m => (show _ ∈ (∅ : Set (P × Req L.blank.branches)) from m).elim

theorem countable_words (A : L.Parameter) (t : P × Req A.branches) :
    t.2.Countable := by
  let _ := A.small.to_subtype
  exact to_countable _

end Local

namespace Model
variable (M : Model T)

def localData : Local M.cut M.pts where
  edge a x b y := T.below a.val x b.val y
  ht q := ⟨_,M.low _ q.property⟩
  fee q := q.val.pay q.val.ht

abbrev Param (M : Model T) := M.localData.Parameter

structure Generic (p : M.pts) (G : Set M.pts) : Prop where
  member : p ∈ G
  upward : ∀ q ∈ G, ∀ r, q ≤ r → r ∈ G
  directed : ∀ q ∈ G, ∀ r ∈ G, ∃ t ∈ G, t ≤ q ∧ t ≤ r
  meets : ∀ D ∈ M.sets, ∃ q ∈ G, q.val ∈ D

def system (p : M.pts) (A : M.Param) : Set (Set M.pts) :=
  {G | M.Generic p G ∧ M.localData.Pass A G}

def trail (x : ℕ) : PathAt M.cut := fun a => T.anc a.val M.cut x

theorem trail_inj : Function.Injective M.trail := by
  intro x y e
  by_contra d
  obtain ⟨a,k,h⟩ := T.separate M.limit d
  exact h (congrFun e ⟨a,k⟩)

theorem trail_legal (x : ℕ) : M.localData.Branch (M.trail x) := by
  have k : Label M.cut x := fun e => (M.limit.1.ne e.symm).elim
  exact ⟨fun a => T.legal (le_of_lt a.property) k,
    fun _ b d => T.anc_lt d (le_of_lt b.property) k⟩

end Model
end OmegaAD.Spec
