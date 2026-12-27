import SingularLocalProgram
noncomputable section
open scoped Flypitch bSet
namespace Singular.Absolute
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z U : Obj P} {A B C : Z}

open Ranks FiniteHeight.Transfinite SingularProduct

theorem originExact (v : Slot → Obj P) (h : (truth Recipe.origin v).atCond p) :
    ∃ q ≤ p, ∃ w, (v .x =ᴮ name P w).atCond q := by
  rw [Recipe.origin,t_and,inf_at] at h
  have e := emptyExact _ _ h.1
  let v' := slots (name P ∅) (v .b) (v .x) (v .w)
  have ok : (truth (coversM Slot.k Slot.x Slot.w) v').atCond p := by
    apply truth_subst _ h.2
    rintro (_|_|_|_) <;> first | exact e | exact eq_refl _ _
  obtain ⟨q,l,b,_,a⟩ := exAt _ _ _ ok
  obtain ⟨r,k,M,_,g⟩ := exAt _ _ _ a
  obtain ⟨s,j,t,_,u⟩ := exAt _ _ _ g
  rw [t_and,inf_at,t_mem] at u
  have o := u.1
  rw [checkM,t_and,inf_at,truth_ordinal] at o
  obtain ⟨z,i,c,f⟩ := Iteration.Prescribe.decide_ordinal b s ((Internal.ordinal_iff ..).mp o.1)
  have eq := eq_trans f (eq_flip (nameOrd _ _))
  let v₁ := add (add (add v' (name P c.toZFSet)) M) t
  let lift := fun i : Slot => some (some (some i))
  have test : (truth (checkM (lift .k) (some (some none)) (some none) none) v₁).atCond z := by
    apply truth_subst _ (Value.down _ i u.1)
    rintro (_|(_|(_|d))) <;> first | exact eq | exact eq_refl _ _
  have me := checkExact (lift .k) (some (some none)) (some none) none v₁
    (A := ∅) rfl rfl (ZFSet.isOrdinal_toZFSet _) test
  have hit := mem_subst (eq_refl _ _) me (Value.down _ i u.2)
  obtain ⟨y,d,w,_,e'⟩ := (name_mem ..).mp hit z le_rfl
  exact ⟨_,d.trans (i.trans (j.trans (k.trans l))),w,e'⟩

theorem itemExact (i : Position) (k j r w e t : Obj P)
    (ek : (k =ᴮ name P top.val).atCond p) (ej : (j =ᴮ name P (adr i)).atCond p)
    (o : (truth Recipe.origin (slots e w w t)).atCond p)
    (m : (r ∈ᴮ w).atCond p) (g : (truth getM (slots k j r w)).atCond p) :
    (r =ᴮ name P (item i)).atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨s,d,X,b⟩ := originExact _ (Value.down _ l o)
  have hit := mem_subst (eq_refl _ _) b (Value.down _ (d.trans l) m)
  obtain ⟨z,f,Y,_,h⟩ := (name_mem ..).mp hit s le_rfl
  have le := f.trans (d.trans l)
  have cert : (truth getM (slots (name P top.val) (name P (adr i)) (name P Y)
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

def valid := Read.validM Rows.queries Slot.k Slot.b Slot.x
variable {T : Trees} [Nonempty (Visible T)]

theorem recordExact (c : Read.Catalogue Rows.queries T) (pr : Properties T)
    (k e M t a : Obj (Visible T)) {p : Visible T}
    (ek : (k =ᴮ name (Visible T) top.val).atCond p)
    (h : (truth Shared.marker (slots e k M t)).atCond p)
    (g : (truth valid (slots k M a a)).atCond p) :
    (a =ᴮ record T).atCond p := by
  have eq := markerExact _ _ (ZFSet.isOrdinal_toZFSet _) ek h
  let v := slots (BoolSet.domain (Visible T)) (name (Visible T) (site K)) a a
  apply (literal c pr.2.2.2.2.2 Slot.k Slot.b Slot.x v rfl rfl p).mp
  apply truth_subst _ g
  intro slot
  cases slot
  · exact eq_trans ek (eq_flip (domainEq _))
  · exact eq
  · exact eq_refl _ _
  · exact eq_refl _ _

end Singular.Absolute
end
