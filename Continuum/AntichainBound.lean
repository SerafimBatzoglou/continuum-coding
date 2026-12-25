import Continuum.ChainPreservation

/-! # The antichain bound used for collecting small witnesses -/

namespace Continuum
open Cardinal
variable {κ μ : Cardinal.{0}} {P : Type} [Preorder P]

def AntichainBound (κ : Cardinal.{0}) (P : Type) [Preorder P] : Prop :=
  ∀ t : Set P, t.Pairwise Incompatible → #t ≤ κ

theorem CCC.bound (cc : CCC P) (inf : ℵ₀ ≤ κ) : AntichainBound κ P :=
  fun t h => (mk_le_aleph0_iff.mpr (cc t h).to_subtype).trans inf

theorem ChainCondition.bound (cc : ChainCondition κ P) : AntichainBound κ P := by
  intro t h
  by_contra! big
  obtain ⟨i,j,n,g⟩ := cc.many (fun x : t => x.val) big.le
  exact h i.property j.property (fun e => n (Subtype.ext e)) g

theorem AntichainBound.mono (cc : AntichainBound κ P) (le : κ ≤ μ) : AntichainBound μ P :=
  fun t h => (cc t h).trans le

end Continuum
