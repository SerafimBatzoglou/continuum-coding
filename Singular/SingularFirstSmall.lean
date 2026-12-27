import SingularFirstHeight
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.First
open Continuum Language Cardinal Godel
open Language.Matrix (add add_none add_some)
open Param (Slots Test key ask give phi)
variable {κ : Cardinal.{0}} {α : Type}

open SmallName Internal Value
open FiniteHeight.Template.Boolean (inj inj_subst inj_witness lists list_truth)
open SingularProduct.Moving (Relative)
open SingularProduct.Moving.Bound (onto)
variable {P Q : Type} [Preorder P] [Preorder Q] {μ : Cardinal.{0}}
    {p : P} {β γ : Ordinal.{0}}

open Ordinal
variable {δ : Ordinal.{0}}

open SingularProduct.Moving

def inclusion (p : P) : Projection (Set.Iic p) P where
  proj := Subtype.val
  mono := fun _ _ h => h
  lift := fun q r k => ⟨⟨r,k.trans q.property⟩,k,le_rfl⟩

theorem restricted [Nonempty P] (h : (firstValue (ground P κ.ord)).atCond p) :
    FirstLimit (Set.Iic p) κ := by
  intro β o k q
  have t := (imp_at ..).mp ((all_at ..).mp h.2 (ground P β)) q.val q.property
    (mem_lt k q.val)
  obtain ⟨r,l,a|a⟩ := Value.casesAt (boundedValue (ground P β)) q.val
  · obtain ⟨u,d,μ,i,b,g⟩ := extract o a
    let z : Set.Iic p := ⟨u,(d.trans l).trans q.property⟩
    exact ⟨z,d.trans l,μ,i,b,fun γ j => (g γ j).imp_right
      (fun f => Bound.up (inclusion p) (p := z) f)⟩
  exact (t _ l ⟨(Internal.ordinal_iff ..).mpr (ground_ord _ _),
    mem_subst (eq_flip (omegaEq _)) (eq_refl _ _) (mem_lt o _),a⟩).elim

theorem smallGround [Nonempty P] (L : SingularHeight.InL)
    (d : ∀ δ, Published (band δ)) (sm : (#P).ord < β)
    (h : (evalF (P := P) (DVec.cons (ground P β) DVec.nil) firstF).atCond p) :
    ∃ δ, aleph δ = max #P ℵ₀ ∧ β = (band δ).ord ∧
      ∃ _ne : Nonempty (Set.Iic p), Over (band δ) (bandSing δ) (Set.Iic p) := by
  rw [firstEq] at h
  obtain ⟨δ,k,rfl⟩ := height h sm
  have ne : Nonempty (Set.Iic p) := ⟨⟨p,le_rfl⟩⟩
  have size : #(Set.Iic p) ≤ #P := mk_le_of_injective (Subtype.val_injective (p := fun q => q ∈ Set.Iic p))
  exact ⟨δ,k,rfl,ne,over (LocalGround.ofL L) (bandSing δ) (bandCof δ) (d δ)
    (size.trans_lt (ord_lt_ord.mp sm)) (restricted h)⟩


end Singular.Wide.First
end
