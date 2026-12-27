import SingularSignalCalibration
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Sentence
open Continuum Cardinal Language
variable {α : Type} {W : Type 1}
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open SmallName Internal Value
open Diagram (Token limit book)
open Stage (Listed see)
open Literal (big enough cells levels)
open FiniteHeight.Template.Boolean (truth_sub list_truth)
open SmallName.Compiled (t_mem t_eq t_and t_neg)
open Ladder (lvl)
open Continuum.Index (rank rank_lt ofOrd rank_ofOrd)
open Iteration.Final (Same)
variable {P : Type} [Preorder P] [Nonempty P] {p r : P} {q : Quiz → Obj P}
  {ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁} {A : Listed K limit (book ch) P}

variable {b x y w : Obj P} {i : Token}

def actual (P : Type) [Preorder P] [Nonempty P] (b x : Obj P) : Input → Obj P :=
  args (fun n => lvl P n.val) (levels P) (ground P K.ord) b x

def checked (f : Existential Input) (q : Quiz → Obj P) (b x w : Obj P) :=
  ordinalValue b ⊓ ((x ⊆ᴮ q (.inl .k)) ⊓ truth f.check (call q b x w))

theorem read_value (e : α → Obj P) (f : Existential Input) (Q : Quiz → α) (i j l : α) :
    truth (read f Q i j l) e = checked f (e ∘ Q) (e i) (e j) (e l) := by
  rw [read,t_and,truth_ordinal,t_and,truth_sub,truth_rename,call_comp]
  rfl

theorem call_eq (h : RightAt q p) (e : (b =ᴮ ground P (rank i)).atCond p) :
    ∀ t, (call q b x w t =ᴮ Language.Matrix.add (actual P (ground P (rank i)) x) w t).atCond p := by
  rintro (_|j)
  · exact eq_refl _ _
  cases j with
  | lvl n => exact h.1 n
  | levels => exact h.2.1
  | apex => exact h.2.2
  | block => exact e
  | result => exact eq_refl _ _

theorem exact_graph (A : Listed K limit (book ch) P) (z : Exact (see A)) :
    (cert K (actual P (ground P (rank i)) x) core).atCond p ↔
      ∀ j, Same p (cells x j) (A.outputs i j) :=
  Literal.graph_exact (x := Input.block) (y := Input.result) (s := Input.levels)
    (k := Input.apex) (c := Input.lvl) (g := actual P (ground P (rank i)) x)
    A z ⟨fun _ => rfl,rfl,rfl⟩ rfl

theorem check_sound (A : Listed K limit (book ch) P) (z : Exact (see A))
    (h : RightAt q p) (e : (b =ᴮ ground P (rank i)).atCond p)
    (m : (checked core q b x w).atCond p) (t : Packed K w) :
    ∀ j, Same p (cells x j) (A.outputs i j) := by
  apply (exact_graph A z).mp
  apply (some_at ..).mpr
  intro r l
  exact ⟨r,le_rfl,⟨w,t⟩,Value.down _ l (truth_subst core.check m.2.2 (call_eq h e))⟩

theorem check_dense (A : Listed K limit (book ch) P) (z : Exact (see A))
    (h : RightAt q p) (e : (b =ᴮ ground P (rank i)).atCond p)
    (sub : (x ⊆ᴮ q (.inl .k)).atCond p) (m : ∀ j, Same p (cells x j) (A.outputs i j)) :
    ∃ r ≤ p, ∃ w : Candidates K P, (checked core q b x w.val).atCond r := by
  obtain ⟨r,l,w,u⟩ := (some_at ..).mp ((exact_graph A z).mpr m) p le_rfl
  have ord := (Internal.ordinal_iff ..).mpr (ord_eq_subst (eq_flip e) (ground_ord _ p))
  exact ⟨r,l,w,Value.down _ l ord,Value.down _ l sub,truth_subst core.check u
    (fun j => eq_flip (Value.down _ l (call_eq h e j)))⟩

end Singular.Signal.Sentence
end
