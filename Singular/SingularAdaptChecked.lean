import SingularAdaptCheckGraph
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt.Apply
open Continuum Cardinal Language
variable {α : Type} {W : Type 1}
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open SmallName Internal Value
open Check (big cells)
open Sentence (Input Quiz Out args call core task compile sigma Prepared read call_comp checked
  read_value unique hit full value subset_shift)
open FiniteHeight.Template.Boolean (truth_sub list_truth)
open SmallName.Compiled (t_mem t_eq t_and t_neg)
open Continuum.Index (rank rank_lt ofOrd rank_ofOrd)
open Iteration.Final (Same)
variable {P : Type} [Preorder P] [Nonempty P] {p r : P} {q : Quiz → Obj P}
  {A : Built top book P}

variable {b x y w : Obj P} {i : Token}

def actual (P : Type) [Preorder P] [Nonempty P] (b x : Obj P) : Input → Obj P :=
  args (fun n => lvl P n.val) (levels P) (ground P top.ord) b x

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

theorem exact_graph (A : Built top book P) (z : Exact (see A)) :
    (cert top (actual P (ground P (rank i)) x) core).atCond p ↔
      ∀ j, Same p (cells x j) (A.outputs i j) :=
  Check.graph_exact (x := Input.block) (y := Input.result) (s := Input.levels)
    (k := Input.apex) (c := Input.lvl) (g := actual P (ground P (rank i)) x)
    A z ⟨fun j => congrArg (fun ρ : Cardinal.{0} => ground P ρ.ord) (low j),rfl,rfl⟩ rfl

theorem check_sound (A : Built top book P) (z : Exact (see A))
    (h : RightAt q p) (e : (b =ᴮ ground P (rank i)).atCond p)
    (m : (checked core q b x w).atCond p) (t : Packed top w) :
    ∀ j, Same p (cells x j) (A.outputs i j) := by
  apply (exact_graph A z).mp
  apply (some_at ..).mpr
  intro r l
  exact ⟨r,le_rfl,⟨w,t⟩,Value.down _ l (truth_subst core.check m.2.2 (call_eq h e))⟩

theorem check_dense (A : Built top book P) (z : Exact (see A))
    (h : RightAt q p) (e : (b =ᴮ ground P (rank i)).atCond p)
    (sub : (x ⊆ᴮ q (.inl .k)).atCond p) (m : ∀ j, Same p (cells x j) (A.outputs i j)) :
    ∃ r ≤ p, ∃ w : Candidates top P, (checked core q b x w.val).atCond r := by
  obtain ⟨r,l,w,u⟩ := (some_at ..).mp ((exact_graph A z).mpr m) p le_rfl
  have ord := (Internal.ordinal_iff ..).mpr (ord_eq_subst (eq_flip e) (ground_ord _ p))
  exact ⟨r,l,w,Value.down _ l ord,Value.down _ l sub,truth_subst core.check u
    (fun j => eq_flip (Value.down _ l (call_eq h e j)))⟩

end Singular.Signal.Adapt.Apply
end
