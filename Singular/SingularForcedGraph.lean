import SingularOrderProjection
/-! One finite vector binds all local witnesses. The exclusion tests and
well-order formula receive only the singular ordinal parameter. -/
noncomputable section
open scoped Flypitch bSet
namespace Singular.ForcedOrders
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
open FiniteHeight.Transfinite Absolute SingularProduct BooleanTest.Game
open FiniteHeight.Template.Boolean (truth_sub small_mono read_vec give_vec)
open Ordinal
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z : Obj P} {T : Trees} [Nonempty (Visible T)]

def output (T : Trees) [Nonempty (Visible T)] (i : Position) :=
  Absolute.val (record T) (item i)
def row (T : Trees) [Nonempty (Visible T)] (full : Bool) (i : Position)
    (x : Obj (Visible T)) := passes full (output T i) x

def six {X : Type*} (a r x u d f : X) : Fin 6 → X := ![a,r,x,u,d,f]
def evaluation : Language.Matrix (Fin 6) := Recipe.evalM 0 1 2 3 4 5

abbrev Args := Option FiniteHeight.Entry
abbrev Slots := Args ⊕ Fin 11
def body (full : Bool) : Language.Matrix Slots :=
  let k := Sum.inl (some FiniteHeight.Entry.k)
  let i := Sum.inl (some FiniteHeight.Entry.b)
  let x := Sum.inl (some FiniteHeight.Entry.x)
  let t : Fin 11 → Slots := Sum.inr
  let m := Read.applyM Shared.marker (t 0) k (t 1) (t 2)
  let a := Read.applyM Absolute.valid k (t 1) (t 3) (t 3)
  let o := Read.applyM Recipe.origin (t 0) (t 4) (t 4) (t 5)
  let g := Read.applyM getM k i (t 6) (t 4)
  let v := evaluation.rename (six (t 3) (t 6) (t 7) (t 8) (t 9) (t 10))
  let w := Read.applyM (chooseM full) (t 0) k (t 7) x
  m.and (a.and (o.and ((Language.Matrix.mem (t 6) (t 4)).and (g.and (v.and w)))))

def formula (full : Bool) : Existential FiniteHeight.Entry :=
  ⟨Language.Matrix.vec none (body full)⟩

def Check (full : Bool) (k i x : Obj P) (t : Fin 11 → Obj P) (p : P) :=
  (truth Shared.marker (slots (t 0) k (t 1) (t 2))).atCond p ∧
  (truth Absolute.valid (slots k (t 1) (t 3) (t 3))).atCond p ∧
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

theorem evalUnique (a r x u d f : Obj P) (A : Obj P) (B : Z)
    (e : (a =ᴮ A).atCond p) (g : (r =ᴮ name P B).atCond p)
    (h : (truth evaluation (six a r x u d f)).atCond p) :
    (x =ᴮ Absolute.val A B).atCond p := by
  have h' : (truth evaluation (six A (name P B) x u d f)).atCond p := by
    apply truth_subst _ h
    intro i
    fin_cases i <;> first | exact e | exact g | exact eq_refl _ _
  exact evalExact 0 1 2 3 4 5 (six A (name P B) x u d f) rfl h'

theorem sound (c : Read.Catalogue Rows.queries T) (pr : Properties T)
    (full : Bool) (i : Position) (x bag : Obj (Visible T)) (p : Visible T)
    (h : (checksRow ω (formula full) (atOrd _ ω i).val x bag).atCond p) :
    (row T full i x).atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨r,d,t,g⟩ := read_vec _ (body full) h q l
  obtain ⟨a,b,o,m,w,e,z⟩ := (check_iff ..).mp g
  have k := eq_flip (nameOrd K.ord r)
  have index := eq_flip (nameOrd i.toOrd.val r)
  have cert := recordExact c pr _ _ _ _ _ k a b
  have j := itemExact i _ _ _ _ _ _ k index o m w
  have v := evalUnique _ _ _ _ _ _ _ _ cert j e
  have zero := emptyExact _ _ (show (truth (Code.empty Slot.k)
      (slots (t 0) (topSet (Visible T) ω) (t 1) (t 2))).atCond r from a.1)
  refine ⟨r,d,?_⟩
  apply truth_subst _ z
  intro slot
  cases slot
  · exact zero
  · exact eq_refl _ _
  · exact v
  · exact eq_refl _ _

end Singular.ForcedOrders
end
