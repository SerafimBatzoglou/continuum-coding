import SingularParamEnumeration
noncomputable section
namespace Singular.Wide.Ordering
open Continuum Language Godel Ranks Syntax Cardinal Ordinal
open Param (Space Record)
variable {κ : Cardinal.{0}} {A : Z}

open scoped Classical
structure Listing (κ : Cardinal.{0}) (X : Type 1) where
  atPos : (Pos κ) → X
  onto : Function.Surjective atPos
  large : Nonempty ((Pos κ) ↪ X)

namespace Listing
variable {X : Type 1} (L : Listing κ X)

noncomputable def first (x : X) :=
  (wellFounded_lt (α := (Pos κ))).min {b | L.atPos b = x} (L.onto x)

theorem hit (x) : L.atPos (L.first x) = x :=
  (wellFounded_lt (α := (Pos κ))).min_mem {b | L.atPos b = x} (L.onto x)

theorem first_inj : Function.Injective L.first := Function.LeftInverse.injective L.hit

theorem earliest (i) : L.first (L.atPos i) ≤ i :=
  le_of_not_gt ((wellFounded_lt (α := (Pos κ))).not_lt_min
    {b | L.atPos b = L.atPos i} (x := i) rfl)

def before (x y : X) := L.first x < L.first y

noncomputable def intoIndex : L.before ↪r (LT.lt : (Pos κ) → _ → _) :=
  ⟨⟨_,L.first_inj⟩,Iff.rfl⟩

instance wellOrder : IsWellOrder X L.before := L.intoIndex.isWellOrder

theorem orderType : Nonempty (L.before ≃r (LT.lt : (Pos κ) → _ → _)) := by
  let r := (LT.lt : (Pos κ) → (Pos κ) → Prop)
  let s := Subrel r (· ∈ Set.range L.first)
  let e : L.before ≃r s := ⟨Equiv.ofInjective _ L.first_inj,Iff.rfl⟩
  have eq : Ordinal.type s = Ordinal.type r := by
    refine le_antisymm (Subrel.relEmbedding r _).ordinal_type_le ?_
    change typeLT (Order.succ κ).ord.ToType ≤ _
    rw [type_toType,ord_le,card_type]
    obtain ⟨f⟩ := L.large
    exact (mk_ord_toType _).symm.le.trans (mk_le_of_injective (e.injective.comp f.injective))
  obtain ⟨g⟩ := type_eq.mp eq
  exact ⟨e.trans g⟩


end Listing

def book (h : Canonical κ A) (b : Bool) : Listing κ (D κ b) :=
  ⟨atPos h b,at_onto h b,size h.inf b⟩

end Singular.Wide.Ordering
end
