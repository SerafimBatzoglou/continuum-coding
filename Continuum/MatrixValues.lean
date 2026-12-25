import Continuum.ProgramValues
import Continuum.BlockValues

/-! # Evaluating the concrete membership matrix in the Boolean universe -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
open Tower Tower.Syntax StationaryName Iteration.Final
variable {n i : ℕ}

open Template Template.Boolean

def inputValues (j : Index m) (Y : Points m → Value P) (d : Value P) : Params m → Obj P :=
  args (levels P m) (atOrd P m j).val (write Y).val (Template.Boolean.bit (m := m) d).val
    (atOrd P m j).val

theorem indexValue (j : Index m) (Y : Points m → Value P) (d : Value P) (p : P) :
    Computes (indexTerm m) (inputValues j Y d) (pointAt P j) p := by
  let x : (inputs m).Ref (fun z => (atIndex z.1).val) := ⟨.inr .index,fun _ => rfl⟩
  have a := ref_value (v := inputValues j Y d) x (atOrd P m j).property p
  exact a.congr (fun z => Subtype.ext (value_at z.1))

theorem compiled_value (cl : AllPoints P) (cap : Collects (ℵ_ 2) P) (h : 2 ≤ n+1)
    (j : Index (n+1)) (Y : Points (n+1) → Value P) (d : Value P) :
    SmallName.cert (base (n+1)) (inputValues j Y d) (compile h).formula =
      Tower.Eval.graph P j Y d := by
  let C := inputs (n+1)
  let X : C.Ref (fun z => z.2.1) := ⟨.inr .x,fun _ => rfl⟩
  let D : C.Ref (fun z => Tower.Syntax.bit (n+1) z.2.2) := ⟨.inr .bit,fun _ => rfl⟩
  have l : Levels (cards (n+1)) (inputValues j Y d) := fun _ _ => rfl
  have a := program_value cl cap h l (j := Prod.fst) (w := indexTerm (n+1)) (J := j)
    (indexValue j Y d) X (d := fun z => z.2.2) D
  have ty : (Tower.Full.points P (n+1)).trace (inputValues j Y d X.slot) = Y :=
    Coordinates.trace_write _ _
  have td : truth (bitCode (C := C) (fun z => z.2.2) D).formula (inputValues j Y d) = d := by
    rw [bitCode,unit_truth]
    exact bit_unit (m := n+1) _
  rw [ty,td] at a
  exact a

theorem realizes (cl : AllPoints P) (cap : Collects (ℵ_ 2) P) (h : 2 ≤ n+1) :
    Template.Boolean.Realizes P (Tower.Syntax.matrix h) := by
  intro j Y d
  rw [← compiled_value cl cap h,SmallName.cert]
  apply iSup_congr
  intro w
  rw [atRow,Tower.Syntax.matrix,truth_rename]
  apply congrArg (truth (compile h).formula.check)
  funext z
  rcases z with (_|i|k)
  · rfl
  · rfl
  · cases k <;> rfl

theorem forces_sigma (_club : Jech113a) (ccc : CCC P) (h : 3 ≤ n+2) (s : Clauses n P) :
    Fol.boolean_realize_sentence (_root_.V (Value P))
      (overH (n+1) (Unified.sigma (n+2) h)) = ⊤ :=
  Template.Boolean.closed ccc (realizes (fun _ r => closure_of_chain r (StationaryName.chain r ccc))
    (ccc.collects (aleph0_le_aleph _)) (n := n) (by omega)) s


end Continuum.FiniteHeight.Values
end
