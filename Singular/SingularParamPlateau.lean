import SingularParamMeaning
noncomputable section
namespace Singular.Wide.Param
open Continuum Language Cardinal Godel Read
open Language.Matrix (add add_none add_some)
open Ranks (I listing)
variable {κ : Cardinal.{0}} {α : Type} {a x y m w b r : Z}

variable {inf : ℵ₀ ≤ κ}
theorem subset (inf : ℵ₀ ≤ κ) (h : x ⊆ y) (m : Tickets.Small κ y) :
    Tickets.Small κ x := by
  have hy := (Height.at_succ inf _).mp m
  exact (Height.at_succ inf _).mpr (ZFSet.hereditarily_iff.mpr
    ⟨(ZFSet.card_mono h).trans hy.self,fun _ hx => hy.mem (h hx)⟩)

theorem goodSmall (inf : ℵ₀ ≤ κ) (d : Good κ a) : Tickets.Small κ a :=
  subset inf d.1.1 (point inf).property

theorem lower (h : Holds inf) : Order.succ κ ≤ 2 ^ ℵ₀ := by
  rw [Order.succ_le_iff,← Ordinal.card_omega0,← Ordinal.card_toZFSet,
    ← ZFSet.card_powerset]
  by_contra! le
  have e : Tickets.Small κ Ordinal.omega0.toZFSet.powerset := by
    apply (Height.at_succ inf _).mpr
    exact ZFSet.hereditarily_iff.mpr ⟨le,fun _ hx =>
      (Height.at_succ inf _).mp (subset inf (ZFSet.mem_powerset.mp hx) (omega inf).property)⟩
  obtain ⟨_,_,z,no,_⟩ := replies h ⟨_,e⟩ (omega inf) (omega inf)
  exact no (ZFSet.mem_powerset.mpr z)

structure Record (κ : Cardinal.{0}) (a : Z) : Prop where
  valid : Good κ a
  only : ∀ b, Good κ b → b = a
  covers : ∀ x, Tickets.Small κ x → Source κ a x

theorem obtains (h : Holds inf) : ∃ a, Record κ a := by
  let o := omega inf
  obtain ⟨_,a,_,_,d,_⟩ := replies h o o o
  have uniq (b : Z) (e : Good κ b) : b = a := by
    obtain ⟨_,_,_,_,_,cmp,_⟩ := replies h o ⟨b,goodSmall inf e⟩ ⟨a,goodSmall inf d⟩
    exact cmp ⟨e,d⟩
  refine ⟨a,d,uniq,?_⟩
  intro x sm
  obtain ⟨_,b,_,_,db,_,src⟩ := replies h o ⟨_,sm⟩ o
  exact uniq b db ▸ src

def enumerate (inf : ℵ₀ ≤ κ) (a : Z) (i : I (Order.succ κ)) :=
  Recipe.value a (listing (inf.trans (Order.le_succ _)) i)

theorem lists (inf : ℵ₀ ≤ κ) (d : Record κ a) (m : Tickets.Small κ x) :
    ∃ i, enumerate inf a i = x := by
  obtain ⟨r,s,c,f⟩ := d.covers x m
  obtain ⟨i,rfl⟩ := (Ranks.list_iff (inf.trans (Order.le_succ _)) r).mpr
    ((site_eq (inf.trans_lt (Order.lt_succ _))).mpr ⟨c,s⟩)
  exact ⟨i,f⟩

theorem upper (inf : ℵ₀ ≤ κ) (d : Record κ a) : 2 ^ κ ≤ Order.succ κ := by
  let U := κ.ord.toZFSet.powerset
  have f (x : Height.Idx U) : ∃ i, enumerate inf a i = (Height.enum U x).val :=
    lists inf d (subset inf (ZFSet.mem_powerset.mp (Height.enum U x).property)
      (point inf).property)
  choose g e using f
  have one : Function.Injective g := by
    intro x y t
    apply (Height.enum U).injective
    exact Subtype.ext ((e x).symm.trans ((congrArg _ t).trans (e y)))
  have h := mk_le_of_injective one
  change κ.ord.toZFSet.powerset.card ≤ #(Order.succ κ).ord.ToType at h
  rwa [ZFSet.card_powerset,Ordinal.card_toZFSet,card_ord,mk_ord_toType] at h

theorem plateau (h : Holds inf) :
    ∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ κ → 2 ^ ν = Order.succ κ := by
  obtain ⟨_,d⟩ := obtains h
  intro ν lo hi
  exact le_antisymm ((power_le_power_left two_ne_zero hi).trans (upper inf d))
    ((lower h).trans (power_le_power_left two_ne_zero lo))

end Singular.Wide.Param
end
