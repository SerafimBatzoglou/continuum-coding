import Continuum.ProductLift

/-! # Simultaneous support bounds for the named lower table, trees and branch product -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value Sealing
variable {θ ρ : Cardinal.{0}} {P R V X Y : Type} [Preorder P] [Preorder R]
    {p q : P} {s : X → Set V} {idx : X → Index ρ} {W : X → P → Prop} {root : Set V}

def Room (θ : Cardinal.{0}) (s : X → Set V) (idx : X → Index ρ)
    (W : X → P → Prop) (root : Set V) (p : P) :=
  ∀ q ≤ p, ∀ (b : Index ρ) (U : Set V), #U ≤ θ →
    ∃ t ≤ q, ∃ x, W x t ∧ b ≤ idx x ∧ root ⊆ s x ∧ s x ∩ U ⊆ root

def Block (s : X → Set V) (idx : X → Index ρ) (W : X → P → Prop)
    (root U : Set V) (b : Index ρ) (p : P) :=
  ∀ t ≤ p, ∀ x, W x t → b ≤ idx x → root ⊆ s x → ¬ s x ∩ U ⊆ root

theorem bounded_pool (A : Arithmetic θ ρ) (cl : ShortClosed ρ P) (size : #Y ≤ θ)
    (T : Y → X → P → Prop) (r : Y → Set V) (no : ∀ y, ∀ q ≤ p, ¬ Room θ s idx (T y) (r y) q) :
    ∃ q ≤ p, ∃ b, ∃ U : Set V, #U ≤ θ ∧ ∀ y, Block s idx (T y) (r y) U b q := by
  let D (y : Y) (q : P) := ∃ b, ∃ U : Set V, #U ≤ θ ∧ Block s idx (T y) (r y) U b q
  have many (y q) (l : q ≤ p) : ∃ t ≤ q, D y t := by
    have h := no y q l
    unfold Room at h
    push Not at h
    exact h
  obtain ⟨q,l,m⟩ := Batch.together A.high cl (size.trans_lt A.lt) p D many (by
    rintro y u v k ⟨b,U,z,f⟩
    exact ⟨b,U,z,fun _ d => f _ (d.trans k)⟩)
  choose b U z g using m
  obtain ⟨a,h⟩ := A.high.strict_bound (size.trans_lt A.lt) b
  exact ⟨q,l,a,⋃ y, U y,Delta.union_bound A.reg.aleph0_le size z,
    fun y t k x w d n e => g y t k x w ((h y).le.trans d) n
      ((inter_subset_inter_right _ (subset_iUnion _ y)).trans e)⟩

theorem Room.thin (h : Room θ s idx W root p) (A : Arithmetic θ ρ) (cl : ShortClosed ρ P)
    (f : X → Y) (size : #Y ≤ θ) :
    ∃ q ≤ p, ∃ y, Room θ s idx (fun x t => W x t ∧ f x = y) root q := by
  by_contra! bad
  obtain ⟨q,l,b,U,z,g⟩ := bounded_pool A cl size (fun y x t => W x t ∧ f x = y)
    (fun _ => root) (fun y q l => bad q l y)
  obtain ⟨t,d,x,w,m,u,e⟩ := h q l b U z
  exact g (f x) t d x ⟨w,rfl⟩ m u e

end Continuum.Preparation
end
