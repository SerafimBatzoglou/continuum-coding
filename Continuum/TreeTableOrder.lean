import Continuum.ProductLift
import Continuum.TableProjection
import Continuum.TableRows

/-! # Composing the tree and table forcings in one Boolean universe -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing

variable {θ ρ κ μ : Cardinal.{0}} {P R I S : Type} [Preorder P] [Preorder R] [Preorder S]
    {π : Projection R P} {A : Arithmetic θ ρ} {Z : I → Stem ρ → Value P}

theorem table_over {d : Table.Address ρ → Value P} (reg : RegularHeight ρ) :
    (Table.Step.prior d).ClosedOver ρ := by
  intro i f a p l
  obtain ⟨z,d,m⟩ := Table.Step.common reg f (Index.small i) a.directed_ge l
  exact ⟨z,d.le,m⟩

theorem table_after (h : TreesAt A Z) (d : Table.Address ρ → Value P)
    (cl : ShortClosed ρ P) :
    TreesAt A (pullTrees (Table.Step.prior d) Z) :=
  h.lift_closed cl (table_over A.high)

theorem over_table (d : Table.Address ρ → Value P) (A : Arithmetic θ ρ) :
    (Table.Step.prior d).OverKnaster (Order.succ ρ) :=
  Table.Step.successor_knaster A.reg.aleph0_le A.exp A.eq

def plantProjection (P : Type) [Preorder P] (A : Arithmetic θ ρ) (I : Type) :
    Projection (P × J A I) (J A I) where
  proj := Prod.snd
  mono _ _ h := h.2
  lift r p l := ⟨(r.1,p),⟨le_rfl,l⟩,le_rfl⟩

def plantNames (P : Type) [Preorder P] (A : Arithmetic θ ρ) (I : Type) :=
  pullTrees (plantProjection P A I) (J.tree A)

theorem plant_after (cl : ShortClosed ρ P) (A : Arithmetic θ ρ) (I : Type) :
    TreesAt A (plantNames P A I) := by
  apply (trees_forced A I).lift_closed J.closed
  intro i f a p l
  obtain ⟨q,k⟩ := cl i (fun j => (f j).1) (fun _ _ t => (a t).1)
  exact ⟨(q,p),le_rfl,fun j => ⟨k j,l j⟩⟩

end Continuum.Preparation
end
