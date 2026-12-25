import Continuum.RaisedProgram
import Continuum.MatrixValues

/-! # Exact truth of the membership matrix at every adjusted index -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)
open Preparation
open Preparation.Batch (width infinite height_le)
open Values (pointAt at_rank Reads reads_lex)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
open Iteration.Final BooleanTest
variable {i n : ℕ} {ρ : Cardinal.{0}}


open Set StationaryName
open Values (at_all at_ex guard_sup guard_inf)
variable {κ μ : Cardinal.{0}}

open Batch.Grove (Bits Proper Branch)
open Tower Tower.Syntax

open Template Template.Boolean

abbrev Entry (m : ℕ) (P : Type) [Preorder P] [Nonempty P] := Candidates (width m) P

def levels (P : Type) [Preorder P] [Nonempty P] (m : ℕ) (i : Fin (m+1)) :=
  ground P (Batch.height i.val).ord

def topSet (P : Type) [Preorder P] [Nonempty P] (m : ℕ) := ground P (Batch.height m).ord

def atOrd (P : Type) [Preorder P] [Nonempty P] (m : ℕ) (j : NodeAt (m+1)) : Entry m P :=
  ⟨pointAt P j,Packed.ground_packed (infinite m) _ (Ordinal.card_le_iff.mpr j.toOrd.property)⟩

abbrev points (P : Type) [Preorder P] [Nonempty P] (m : ℕ) :=
  Coordinates.ord P (Batch.height m).ord

def write (x : NodeAt m → Value P) : Entry m P :=
  ⟨(points P m).write x,(points P m).packed_write (infinite m)
    ((mk_ord_toType _).le.trans (height_le m)) (packed_point (height_le m)) x⟩

def flag (m : ℕ) (d : Value P) : Entry m P := by
  refine ⟨(Template.Boolean.bit (m := 0) d).val,?_⟩
  obtain ⟨I,l,g,h⟩ := (Template.Boolean.bit (m := 0) d).property
  exact ⟨I,l.trans (show base 0 ≤ width m by simpa [base] using infinite m),g,h⟩

def inputValues (j : NodeAt (m+1)) (Y : NodeAt m → Value P) (d : Value P) : Params m → Obj P :=
  args (levels P m) (atOrd P m j).val (write Y).val (flag m d).val (atOrd P m j).val

theorem indexValue (j : NodeAt (m+1)) (Y : NodeAt m → Value P) (d : Value P) (p : P) :
    Computes (indexTerm m) (inputValues j Y d) (pointAt P j) p := by
  let x : (inputs m).Ref (fun z => (atIndex z.1).val) := ⟨.inr .index,fun _ => rfl⟩
  have a := ref_value (v := inputValues j Y d) x (atOrd P m j).property p
  exact a.congr (fun z => Subtype.ext (value_at z.1))

def atRow (F : Language.Matrix (Params m)) (j : NodeAt (m+1)) (Y : NodeAt m → Value P)
    (d : Value P) (w : Entry m P) :=
  truth F (Template.args (levels P m) (atOrd P m j).val (write Y).val (flag m d).val w.val)

theorem matrix_iff {t : Batch.Rows n P} (r : t.Decoded) (key : Batch.Arrays.LiteralValues t)
    (cap : CollectsAt (width (n+1)) P) (h : 2 ≤ n+1) (j : NodeAt (n+2))
    (Y : NodeAt (n+1) → Value P) (b : Value P)
    (g : ∀ k x, Batch.Grove.Exact (t.B 0 (Batch.bottom n (j,k,x))) (lit (row Y b k) x))
    (X : NodeAt (n+1) → Value P) (d : Value P) (p : P) :
    (⨆ w, atRow (Tower.Syntax.matrix h) j X d w).atCond p ↔
      ∀ k, Same p (row X d k) (row Y b k) := by
  let C := inputs (n+1)
  let A : C.Ref (fun z => z.2.1) := ⟨.inr .x,fun _ => rfl⟩
  let D : C.Ref (fun z => Tower.Syntax.bit (n+1) z.2.2) := ⟨.inr .bit,fun _ => rfl⟩
  have l : Levels (cards (n+1)) (inputValues j X d) := fun _ _ => rfl
  have a := program_iff r key cap h l (j := Prod.fst) (w := indexTerm (n+1)) (J := j)
    (indexValue j X d) A (d := fun z => z.2.2) D Y b g p
  have ty : (Coordinates.ord P (Batch.height (n+1)).ord).trace (inputValues j X d A.slot) = X :=
    Coordinates.trace_write _ _
  have td : truth (bitCode (C := C) (fun z => z.2.2) D).formula (inputValues j X d) = d := by
    rw [bitCode,unit_truth]
    exact bit_unit (m := 0) _
  rw [ty,td] at a
  refine Iff.trans ?_ a
  suffices e : (⨆ w, atRow (Tower.Syntax.matrix h) j X d w) =
      SmallName.cert (width (n+1)) (inputValues j X d) (compile h).formula by rw [e]; rfl
  rw [SmallName.cert]
  apply iSup_congr
  intro w
  rw [atRow,Tower.Syntax.matrix,truth_rename]
  apply congrArg (truth (compile h).formula.check)
  funext z
  rcases z with (_|i|k)
  · rfl
  · rfl
  · cases k <;> rfl

end Continuum.FiniteHeight.Raised
end
