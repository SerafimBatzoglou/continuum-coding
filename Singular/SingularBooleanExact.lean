import SingularBooleanItem
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.BooleanOrders
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
open FiniteHeight.Transfinite
open SingularProduct.Moving (Stage Scale Wiring Columns select Sep Result)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z U : Obj P} {A B C : Z} {m : Ordinal.{0}}

open Absolute (getM getEval originExact markerExact)
theorem itemExact (i : Positions m) (k j r w e t : Obj P)
    (ek : (k =ᴮ name P (aleph m).ord.toZFSet).atCond p) (ej : (j =ᴮ name P (adr i)).atCond p)
    (o : (truth Recipe.origin (slots e w w t)).atCond p)
    (memw : (r ∈ᴮ w).atCond p) (g : (truth getM (slots k j r w)).atCond p) :
    (r =ᴮ name P (item i)).atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨s,d,X,b⟩ := originExact _ (Value.down _ l o)
  have hit := mem_subst (eq_refl _ _) b (Value.down _ (d.trans l) memw)
  obtain ⟨z,f,Y,_,h⟩ := (name_mem ..).mp hit s le_rfl
  have le := f.trans (d.trans l)
  have cert : (truth getM (slots (name P (aleph m).ord.toZFSet) (name P (adr i)) (name P Y)
      (name P X))).atCond z := by
    apply truth_subst _ (Value.down _ le g)
    intro slot
    cases slot
    · exact Value.down _ le ek
    · exact Value.down _ le ej
    · exact h
    · exact Value.down _ f b
  rw [groundTest] at cert
  have y := (listedAt i Y).mp ⟨X,(getEval ..).mp cert⟩
  exact ⟨z,f.trans d,by rw [y]; exact h⟩

def valid := Read.validM queries Slot.k Slot.b Slot.x
variable {R : Type} [Preorder R] {S : Scale (aleph m)}
    {T : SingularProduct.Moving.Table (aleph m)} {σ : Wiring (aleph m) R (Columns (aleph m))}
    [Nonempty (Stage S T σ)]
theorem recordExact (c : Literal (Tickets.zone S) S T σ)
    (k e M t a : Obj (Stage S T σ)) {p : Stage S T σ}
    (ek : (k =ᴮ name (Stage S T σ) (aleph m).ord.toZFSet).atCond p)
    (h : (truth Shared.marker (slots e k M t)).atCond p)
    (g : (truth valid (slots k M a a)).atCond p) :
    (a =ᴮ Tickets.bookName S T σ).atCond p := by
  have eq := markerExact _ _ (ZFSet.isOrdinal_toZFSet _) ek h
  let v := slots (Zone.domain (aleph m) (Stage S T σ)) (name (Stage S T σ) (site (aleph m))) a a
  apply ((c _).2 _ Slot.k Slot.b Slot.x v rfl rfl p).mp
  apply truth_subst _ g
  intro slot
  cases slot
  · exact eq_trans ek (eq_flip (Zone.domainEq _))
  · exact eq
  · exact eq_refl _ _
  · exact eq_refl _ _


end Singular.Wide.BooleanOrders
end
