import OmegaAD.CopyGraph

/-! Separate from the two family claims. These require the
no-new-reals model. -/
noncomputable section
open scoped Flypitch bSet
namespace OmegaAD
open Continuum Value Logic Forcing SmallName

namespace Space
open Model

structure Topology (e : Table) (C : Bits) (P : Type) [Preorder P] [Nonempty P] : Prop where
  copyData : ClosedCopy e C P
  value : EmbeddingValue (copy (P := P) e C) = ⊤
  injective : ∀ z w : Name P, Equal (copy e C z) (copy e C w) = Equal z w
  graphValue : ∀ X Y : Obj P, (bSet.pair X Y ∈ᴮ graph P e C) =
    (X ∈ᴮ powers P) ⊓ (Y =ᴮ write (copy e C (trace X)))
  rangeValue : ∀ X : Obj P, (X ∈ᴮ image P e C) = (X =ᴮ write (copy e C (back (trace X))))
  subfamily : ∀ X : Obj P, (X ∈ᴮ image P e C) ≤ (X ∈ᴮ familySet P false)

theorem topology {P : Type} [Preorder P] [Nonempty P] {e : Table} {C : Bits}
    (s : CS.Sound P) (d : Designated e C P) : Topology e C P := by
  have h := embedding s d.covers d
  exact ⟨h,embedding_value h,injective h,edge,image_iff h,subfamily h⟩

end Space

namespace Projection
open BV

structure Projects (P : Type) [Preorder P] [Nonempty P] {k : ℕ} (R : Rel k) : Prop where
  ordinary : ∀ X : Literal.V, V.holds R X ↔ (formula false).holds height.toZFSet X ∧
    V.relates R (V.get 1 X) (V.get 2 X)
  family : ∀ X : Obj P, (X ∈ᴮ BV.family R P) = holds R X
  equation : ∀ X : Obj P, holds R X =
    (formula false).truth (Model.K P) X ⊓ relates R (get 1 X) (get 2 X)
  almost : Model.almostDisjoint (BV.family R P) = ⊤
  projects : ∀ b : Obj P, rangeValue R b = projection R b
  fiber : ∀ b X : Obj P, (X ∈ᴮ BV.fiber R b) = (X ∈ᴮ BV.family R P) ⊓ (get 1 X =ᴮ b)
  full : ∀ b : Obj P, rangeValue R b ≤ Moore.Common.sameSize (BV.fiber R b) (Model.powers P)

theorem projects {P : Type} [Preorder P] [Nonempty P] {e : Table} {C : Bits}
    (s : CS.Sound P) (d : Designated e C P) (a : Model.Semantics P)
    {k : ℕ} (R : Rel k) : Projects P R :=
  ⟨V.eval R,BV.member R,BV.eval R,ad R (a.1 false).2.1,range_eq R s d,
    fiber_mem R,size R s d⟩

end Projection

structure Further (e : Table) (C : Bits) (P : Type) [Preorder P] [Nonempty P] : Prop where
  closed : Space.Topology e C P
  project : ∀ k (R : Projection.Rel k), Projection.Projects P R

theorem further {P : Type} [Preorder P] [Nonempty P] {e : Table} {C : Bits}
    (r : CS.Result e C P) : Further e C P :=
  ⟨Space.topology r.sound r.certificate,
    fun _ => Projection.projects r.sound r.certificate r.semantic⟩

end OmegaAD
