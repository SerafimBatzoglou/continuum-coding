import Continuum.FixedColumns
import Continuum.RegularClosure
import Continuum.HeightFactors
import Continuum.TreeBounds

/-! # The table lemma for every regular uncountable height (unified §7) -/

noncomputable section
namespace Continuum.Table
open Cardinal Value StationaryName Preparation
open Preparation.Batch (SingleCell Board ReadAt projectBoard)
open BooleanTest.Game (pick_at)

variable {ρ : Cardinal.{0}} {P R : Type} [Preorder P] [Preorder R]
    {d : Address ρ → Bool} {Z : Board ρ P}

def Correct [Nonempty P] (d : Address ρ → Bool) (Z : Board ρ P) :=
  SingleCell Z ∧ ∀ b : Address ρ, ∀ p : P, ReadAt Z b (d b) p

theorem Correct.exact [Nonempty P] (h : Correct d Z) (reg : RegularHeight ρ)
    (keep : RegularIn ρ P) (b : Address ρ) (x : Bool) (p : P) :
    ReadAt Z b x p ↔ x = d b :=
  ⟨fun m => ReadAt.unique reg (keep.closure reg) (namedEnum P (enumeration b))
    (named_bij _) h.1 m (h.2 b p),fun e => e.symm ▸ h.2 b p⟩

theorem Correct.lift [Nonempty P] [Nonempty R] (h : Correct d Z) (π : Projection R P) :
    Correct d (projectBoard π Z) :=
  ⟨fun i j a b r => h.1 i j a b (π.proj r),fun b _ => (h.2 b _).lift π⟩

namespace Cond

theorem written_correct (reg : RegularHeight ρ) (d : Address ρ → Bool) :
    let _ := nonempty reg d
    Correct d (written d) := by
  let _ := nonempty reg d
  refine ⟨fun _ _ _ _ _ => unique_value d,?_⟩
  intro b p
  refine ⟨namedEnum _ (enumeration b),visited d b,named_bij _ p,visit_club d reg b p,?_⟩
  intro u q l m
  exact pick_at (column (enumeration b) u)
    ⟨fun s _ => ⟨s,le_rfl,column_type _ _ _⟩,visit_bit d b u q m⟩

theorem table (reg : RegularHeight ρ) (pow : ∀ κ < ρ, ρ ^ κ ≤ ρ) (d : Address ρ → Bool) :
    let _ := nonempty reg d
    Nonempty (Cond d) ∧ ShortClosed ρ (Cond d) ∧ PairKnaster (Order.succ ρ) (Cond d) ∧
    RegularIn ρ (Cond d) ∧ SingleCell (written d) ∧
    (∀ (b : Address ρ) x p, ReadAt (written d) b x p ↔ x = d b) ∧
    ∀ (R : Type) [Preorder R] [Nonempty R] (π : Projection R (Cond d)),
      RegularIn ρ R → ∀ (b : Address ρ) x p,
        ReadAt (projectBoard π (written d)) b x p ↔ x = d b := by
  let _ := nonempty reg d
  have cl : ShortClosed ρ (Cond d) :=
    fun i f h => lower f h.directed_ge reg (Index.small i)
  have keep := regular_in reg (closure_points reg (Projection.id _) cl (trivial_cc reg _))
  have h := written_correct reg d
  refine ⟨inferInstance,cl,?_,keep,h.1,h.exact reg keep,
    fun _ _ _ π r => (h.lift π).exact reg r⟩
  intro I f big
  obtain ⟨s,k,g⟩ := knaster reg (Sealing.roots_of_pow reg.unct.le pow) f
    (Order.succ_le_iff.mp big)
  exact ⟨s,Order.succ_le_iff.mpr k,g⟩

end Cond
end Continuum.Table
end
