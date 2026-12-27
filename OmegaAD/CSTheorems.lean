import OmegaAD.Display

/-! External general preservation theorems, restricted to the
verified presentation. No hypothesis here mentions the book, the
activation rule, the diamond dictionary, or the family. UniversalTest is
a theorem schema interpreted in each coding universe. See the discussion
of the forcing theorem and the iteration inputs in SUPPLEMENT.md. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Value Cardinal OmegaAD.Tree Neutral.Long Set

def Iterates (e : Table) (T : I → Ground) (W : Program) (X : Set J) : Prop :=
  FS.GroundCC e T ∧ IsLowerSet X ∧ ∀ i ∈ X, Display e T W i

structure Preservation : Prop where
  proper : UniversalTest → ∀ (e : Table) (T : I → Ground) (W : Program) (X : Set J),
    Iterates e T W X → @Moore.PhiTree.Proper (Plan alphabet X) (W.order X)
  noReals : UniversalTest → ∀ (e : Table) (T : I → Ground) (W : Program) (X : Set J),
    Iterates e T W X → @Neutral.Adjust.Decides (Plan alphabet X) (W.order X) ℵ₁
  chain : Prepare.CH → Prepare.GCH1 → UniversalTest →
    ∀ (e : Table) (T : I → Ground) (W : Program) (X : Set J),
    Iterates e T W X → @ChainCondition (Order.succ ℵ₁) (Plan alphabet X) (W.order X)
  suslin : UniversalTest → ∀ (e : Table) (T : I → Ground) (W : Program) (X : Set J),
    Iterates e T W X → ∀ D : Roots T, source e D.support → ∀ pol,
    @Roots.Finds T D (Plan alphabet X) (W.order X) pol

variable {e : Table} {T : I → Ground} {W : Program} {X : Set J}

theorem keep (h : Preservation) (ch : Prepare.CH) (g : Prepare.GCH1)
    (t : Iterates e T W X) : @Sound (Plan alphabet X) (W.order X) ∧
    @Protected e T (Plan alphabet X) (W.order X) := by
  let _ := W.order X
  exact ⟨⟨h.proper test _ _ _ _ t,h.noReals test _ _ _ _ t,
    h.chain ch g test _ _ _ _ t⟩,h.suslin test _ _ _ _ t⟩

end OmegaAD.CS
