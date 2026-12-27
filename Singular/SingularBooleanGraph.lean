import SingularBooleanProjection
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.BooleanOrders
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
open FiniteHeight.Transfinite
open SingularProduct.Moving (Stage Scale Wiring Columns select Sep Result)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z U : Obj P} {A B C : Z} {δ : Ordinal.{0}}

open BooleanTest.Game
open FiniteHeight.Template.Boolean (truth_sub small_mono read_vec give_vec)
open ForcedOrders (chooseM emptyN)
variable {R : Type} [Preorder R] {S : Scale (aleph δ)}
    {T : SingularProduct.Moving.Table (aleph δ)} {σ : Wiring (aleph δ) R (Columns (aleph δ))}
    [Nonempty (Stage S T σ)]

open Absolute (getM emptyExact)
open ForcedOrders (six evaluation Args Slots evalUnique)

def output (i : Positions δ) :=
  Absolute.val (Tickets.bookName S T σ) (item i)
def row (full : Bool) (i : Positions δ) (x : Obj (Stage S T σ)) :=
  passes δ full (output (S := S) (T := T) (σ := σ) i) x

def body (full : Bool) : Language.Matrix Slots :=
  let k := Sum.inl (some FiniteHeight.Entry.k)
  let i := Sum.inl (some FiniteHeight.Entry.b)
  let x := Sum.inl (some FiniteHeight.Entry.x)
  let t : Fin 11 → Slots := Sum.inr
  let m := Read.applyM Shared.marker (t 0) k (t 1) (t 2)
  let a := Read.applyM valid k (t 1) (t 3) (t 3)
  let o := Read.applyM Recipe.origin (t 0) (t 4) (t 4) (t 5)
  let g := Read.applyM getM k i (t 6) (t 4)
  let v := evaluation.rename (six (t 3) (t 6) (t 7) (t 8) (t 9) (t 10))
  let w := Read.applyM (chooseM full) (t 0) k (t 7) x
  m.and (a.and (o.and ((Language.Matrix.mem (t 6) (t 4)).and (g.and (v.and w)))))

def formula (full : Bool) : Existential FiniteHeight.Entry :=
  ⟨Language.Matrix.vec none (body full)⟩

def Check (full : Bool) (k i x : Obj P) (t : Fin 11 → Obj P) (p : P) :=
  (truth Shared.marker (slots (t 0) k (t 1) (t 2))).atCond p ∧
  (truth valid (slots k (t 1) (t 3) (t 3))).atCond p ∧
  (truth Recipe.origin (slots (t 0) (t 4) (t 4) (t 5))).atCond p ∧
  (t 6 ∈ᴮ t 4).atCond p ∧
  (truth getM (slots k i (t 6) (t 4))).atCond p ∧
  (truth evaluation (six (t 3) (t 6) (t 7) (t 8) (t 9) (t 10))).atCond p ∧
  (truth (chooseM full) (slots (t 0) k (t 7) x)).atCond p

theorem check_iff (full : Bool) (k i x bag : Obj P) (t : Fin 11 → Obj P) (p : P) :
    (truth (body full) (Sum.elim (add (FiniteHeight.entry k i x) bag) t)).atCond p ↔
      Check full k i x t p := by
  let u := Sum.elim (add (FiniteHeight.entry k i x) bag) t
  have eq : u ∘ six (.inr 3) (.inr 6) (.inr 7) (.inr 8) (.inr 9) (.inr 10) =
      six (t 3) (t 6) (t 7) (t 8) (t 9) (t 10) := by
    funext j
    fin_cases j <;> rfl
  simp only [body,t_and,t_mem,inf_at,applied,truth_rename,Check]
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ (truth evaluation
    (u ∘ six (.inr 3) (.inr 6) (.inr 7) (.inr 8) (.inr 9) (.inr 10))).atCond p ∧ _ ↔ _
  rw [eq]
  rfl

theorem sound (c : Literal (Tickets.zone S) S T σ)
    (full : Bool) (i : Positions δ) (x bag : Obj (Stage S T σ)) (p : Stage S T σ)
    (h : (checksRow δ (formula full) (atOrd _ δ i).val x bag).atCond p) :
    (row (S := S) (T := T) (σ := σ) full i x).atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨r,d,t,g⟩ := read_vec _ (body full) h q l
  obtain ⟨a,b,o,m,w,e,z⟩ := (check_iff ..).mp g
  have k := eq_flip (nameOrd (aleph δ).ord r)
  have index := eq_flip (nameOrd i.toOrd.val r)
  have cert := recordExact c _ _ _ _ _ k a b
  have j := itemExact i _ _ _ _ _ _ k index o m w
  have v := evalUnique _ _ _ _ _ _ _ _ cert j e
  have zero := emptyExact _ _ (show (truth (Code.empty Slot.k)
      (slots (t 0) (topSet (Stage S T σ) δ) (t 1) (t 2))).atCond r from a.1)
  refine ⟨r,d,?_⟩
  apply truth_subst _ z
  intro slot
  cases slot
  · exact zero
  · exact eq_refl _ _
  · exact v
  · exact eq_refl _ _


end Singular.Wide.BooleanOrders
end
