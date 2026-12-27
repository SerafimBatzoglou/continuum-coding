import SingularSignalExclude
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Prescription
open Continuum Cardinal Value Set Preparation Preparation.Batch
open BooleanTest StationaryName Iteration.Prescribe
open Preparation.Batch.Arrays
local notation "height" => Continuum.Preparation.Batch.height
local notation "Ix" => Continuum.Index
variable {P R V I J X Y : Type} [Preorder P] [Preorder R] {p q : P}
    {ρ : Projection R P} {m : ℕ}
    {ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁}

abbrev Layer (P : Type) := Arrays.Order P Arrays.Data
def back (P : Type) [Preorder P] : Projection (Layer P) P :=
  (Arrays.ranked P Arrays.Data).toProjection

theorem onto (P : Type) [Preorder P] : Function.Surjective (back P).proj := Arrays.onto

theorem closedRank : ShortClosed ℵ₁ (Ix (height 1))ᵒᵈ := by
  intro i f _
  obtain ⟨a,k⟩ := (height_reg 0).strict_bound
    ((Continuum.Index.small i).trans_eq Arrays.first_card.symm)
    (fun j => OrderDual.ofDual (f j))
  exact ⟨OrderDual.toDual a,fun j => (k j).le⟩

theorem over (P : Type) [Preorder P] : (back P).ClosedOver ℵ₁ :=
  Projection.ClosedOver.comp (Projection.left_closed P closedRank)
    (Projection.left_closed _ A.shortClosed) (fun _ => rfl)

theorem pair (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (k : PairKnaster (_root_.Order.succ ℵ₁) P) :
    PairKnaster (_root_.Order.succ ℵ₁) (Layer P) := by
  have j : PairKnaster (_root_.Order.succ ℵ₁) (A Arrays.Data) := by
    rw [Size.succ_one]; exact A.pairKnaster ch
  have t : PairKnaster (_root_.Order.succ ℵ₁) (Ix (height 1))ᵒᵈ := by
    intro I f b
    exact ⟨univ,by rwa [mk_univ],fun i _ j _ => ⟨min (f i) (f j),min_le_left _ _,min_le_right _ _⟩⟩
  intro I f b
  exact PairKnaster.prod (P := P × (Ix (height 1))ᵒᵈ) (R := A Arrays.Data)
    (PairKnaster.prod k t) j f b

omit [Preorder P] in
theorem layerSize {ρ' : Cardinal.{0}} (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (cap : ℵ_ 2 ≤ ρ')
    (sm : #P ≤ ρ') : #(Layer P) ≤ ρ' := by
  have i := (aleph0_le_aleph _).trans cap
  have h : #((Ix (height 1))ᵒᵈ) ≤ ℵ_ 2 := (mk_ord_toType _).le.trans
    (Arrays.first_card.le.trans Size.aleph12)
  exact Singular.Signal.Board.times i (Singular.Signal.Board.times i sm (h.trans cap))
    ((Size.countable_forcing ch (Size.prod (vertices ch)
      ((mk_ord_toType _).le.trans Size.aleph12))).trans cap)

theorem enough (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (cl : ShortClosed ℵ₁ P) (k : PairKnaster (_root_.Order.succ ℵ₁) P) :
    NoLists P ∧ Arrays.Wide P ∧ NoLists (Layer P) ∧ CountPool (Layer P) ∧ Arrays.Wide (Layer P) := by
  have h := pools ch cl (cc_of_knaster (aleph0_lt_aleph_one.le.trans (_root_.Order.le_succ _)) k)
  exact ⟨h.1,h.2.2,pools ch ((over P).closed cl)
    (cc_of_knaster (aleph0_lt_aleph_one.le.trans (_root_.Order.le_succ _)) (pair ch k))⟩

end Singular.Signal.Prescription
end
