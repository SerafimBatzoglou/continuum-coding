import Continuum.NamedGraph

/-! # Interchanging the last branch product with the countably closed split order -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing
variable {β θ ρ κ μ : Cardinal.{0}} {P R I : Type} [Preorder P] [Preorder R]
    {Z : I → Stem ρ → Value P}
    {π : Projection R P} {C : I → Value R}

open Iteration.Prescribe (compose)
open FiniteHeight (base)
open FiniteHeight.Tower (inf regular)
variable {V E : Type} [Preorder E]

namespace PickOrder

abbrev withExtra (θ : Cardinal.{0}) (π : Projection R P) (Z : I → Stem ρ → Value P)
    (C : I → Value R) (E : Type) [Preorder E] :=
  PickOrder θ (compose (Projection.left R E) π) Z (fun j => pull (Projection.left R E) (C j))

def unpack (x : withExtra θ π Z C E) : PickOrder θ π Z C × E :=
  (⟨x.first.1,x.supp,x.small,x.node,x.active,x.valid⟩,x.first.2)

def pack (x : PickOrder θ π Z C × E) : withExtra θ π Z C E :=
  ⟨(x.1.first,x.2),x.1.supp,x.1.small,x.1.node,x.1.active,x.1.valid⟩

theorem unpack_le {x y : withExtra θ π Z C E} : unpack x ≤ unpack y ↔ x ≤ y :=
  ⟨fun l => ⟨⟨l.1.1,l.2⟩,l.1.2⟩,fun l => ⟨⟨l.1.1,l.2⟩,l.1.2⟩⟩

def interchange : withExtra θ π Z C E ≃o PickOrder θ π Z C × E where
  toFun := unpack
  invFun := pack
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := unpack_le

def extra : Projection (withExtra θ π Z C E) E where
  proj x := x.first.2
  mono _ _ l := l.1.2
  lift x e l := ⟨pack ((unpack x).1,e),unpack_le.mp ⟨le_rfl,l⟩,le_rfl⟩

def drop : Projection (withExtra θ π Z C E) (PickOrder θ π Z C) where
  proj x := (unpack x).1
  mono _ _ l := (unpack_le.mpr l).1
  lift x y l := ⟨pack (y,x.first.2),unpack_le.mp ⟨l,le_rfl⟩,le_rfl⟩

theorem drop_closed (cl : ShortClosed θ E) :
    (drop (θ := θ) (π := π) (Z := Z) (C := C) (E := E)).ClosedOver θ := by
  intro i f a p k
  obtain ⟨e,l⟩ := cl i (fun j => (f j).first.2) (fun _ _ m => (a m).1.2)
  exact ⟨pack (p,e),le_rfl,fun j => unpack_le.mp ⟨k j,l j⟩⟩

end PickOrder

def split_rule (R V : Type) [Preorder R] (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    TraceRule ℵ₁ (Projection.left R (A V)) V := by
  have size (a : Set V) (m : #a < ℵ₁) : #(a → Mu) ≤ ℵ₁ := by
    have _ : Countable a := mk_le_aleph0_iff.mp
      (Order.lt_succ_iff.mp (m.trans_eq succ_aleph0.symm))
    exact mu_functions ch a
  refine ⟨fun x => x.2.dom,fun x =>
    (mk_le_aleph0_iff.mpr x.2.small.to_subtype).trans_lt aleph0_lt_aleph_one,
    fun a m x => number (size a m) (fun i => x.2.val i.val),?_⟩
  intro a m x y sub e r l k
  have eq := (number (size a m)).injective e
  obtain ⟨z,u,v⟩ := A.compatible (p := x.2) (q := y.2)
    (fun i h g => congrFun eq ⟨i,sub ⟨h,g⟩⟩)
  exact ⟨(r,z),⟨l,u⟩,⟨k,v⟩,le_rfl⟩

theorem split_rule_first (R V : Type) [Preorder R] (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    Nonempty (TraceRule (base 1) (Projection.left R (A V)) V) := by
  rw [FiniteHeight.Tower.Syntax.first_eq]
  exact ⟨split_rule R V ch⟩

end Continuum.Preparation
end
