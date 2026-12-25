module

public import Continuum.RealNames

/-! # No parameter-free Π₂ bound can be enforced by a sufficiently large last Cohen product in the name semantics -/

@[expose] public section
namespace Continuum.SmallName
open Cardinal Language

variable {κ : Cardinal.{0}} {P R : Type}

open Cohen
variable {I U E : Type} [Fintype U] [Fintype E] {φ : PiTwo U E} (inf : ℵ₀ ≤ κ)

/-- No antichain or preservation property is assumed here. The bound
is on ground-indexed families of pairwise forced-distinct names. -/
def BoundsReals (inf : ℵ₀ ≤ κ) (φ : PiTwo U E) (τ : Cardinal.{0}) :=
  ∀ (J : Type) (p : AddReals J), allLocal κ p φ →
    ∀ (X : Type) (f : X → SmallName κ (AddReals J)),
      (∀ i, IsReal inf (f i) p) →
      (∀ i j, i ≠ j → ∀ q ≤ p, ¬ same (f i) (f j) q) → #X ≤ τ

theorem terminal {τ : Cardinal.{0}} (large : κ ≤ #I) (p : AddReals I)
    (bound : BoundsReals inf φ τ) : ¬ allLocal κ p φ := by
  intro yes
  let J := I ⊕ Index (Order.succ τ)
  let e : I ↪ J := ⟨Sum.inl,Sum.inl_injective⟩
  have more : τ < #J := by
    rw [← Order.succ_le_iff]
    exact (mk_ord_toType _).symm.le.trans (mk_le_of_injective
      (show Function.Injective (Sum.inr : Index (Order.succ τ) → J) from Sum.inr_injective))
  exact more.not_ge (bound J _ (all_transfer inf large e yes) J (realName inf)
    (fun i => realName_real _ i _) (fun _ _ ne q _ => different inf ne q))

theorem terminal_forces {τ : Cardinal.{0}} (large : κ ≤ #I) (p : AddReals I)
    (bound : BoundsReals inf φ τ) : ¬ forces κ p φ :=
  fun yes => terminal inf large p bound fun _ le =>
    (local_iff le inf (cohen_ccc I) p φ).mpr yes

end Continuum.SmallName
