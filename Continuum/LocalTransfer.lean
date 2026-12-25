module

public import Continuum.NameWiden
public import Continuum.CohenTransfer

/-! # Transfer with no syntactic size restriction on the local lists -/

@[expose] public section
namespace Continuum.SmallName
open Cardinal Language

variable {κ : Cardinal.{0}} {P R : Type}

variable {I J U E : Type} [Fintype U] [Fintype E] {φ : PiTwo U E}
variable {μ ν : Cardinal.{0}}

theorem cohen_ccc (I : Type) : CCC (Cohen.AddReals I) :=
  Thins.ccc (Cohen.thins isRegular_aleph0 Delta.finite_roots)

theorem local_transfer (inf : ℵ₀ ≤ κ) (large : κ ≤ #I) (e : I ↪ J)
    (a : κ ≤ μ) (b : κ ≤ ν) {p : Cohen.AddReals I} (yes : localForces κ μ p φ) :
    localForces κ ν (Cohen.push (e.prodMap (Function.Embedding.refl ℕ)) p) φ :=
  (local_iff b inf (cohen_ccc J) _ _).mpr (add_reals inf large e
    ((local_iff a inf (cohen_ccc I) _ _).mp yes))

/-- The bound on the ambient representation may be arbitrarily large. -/
def allLocal (κ : Cardinal.{0}) {P : Type} [Preorder P] (p : P) (φ : PiTwo U E) :=
  ∀ μ, κ ≤ μ → localForces κ μ p φ

theorem all_transfer (inf : ℵ₀ ≤ κ) (large : κ ≤ #I) (e : I ↪ J)
    {p : Cohen.AddReals I} (yes : allLocal κ p φ) :
    allLocal κ (Cohen.push (e.prodMap (Function.Embedding.refl ℕ)) p) φ :=
  fun _ b => local_transfer inf large e le_rfl b (yes κ le_rfl)

end Continuum.SmallName
