import SingularAdaptCells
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
open StationaryName (Name)

theorem value_eq (f : Existential Input) (e : Quiz → Obj P) (y : Out → Obj P)
    (cap : Bounds top P) (sm : Packed top (e (.inl .o))) :
    truth (compile f).body (Sum.elim e y) = value f e y := by
  rw [compile,task,truth_imp,trial_value _ _ cap sm,truth_or,Ladder.escapeValue]
  simp only [value,hit,full,unique,t_and,truth_imp,truth_ordinal,truth_sub,t_neg,t_mem,t_eq,
    read_value,Sum.elim_inl,Sum.elim_inr]
  rfl

def packed (q : Quiz → Obj P) := ∀ i, Packed top (q i)

def reply (f z b w x u : Candidates top P) : Out → Candidates top P :=
  Sum.elim (Transfer.reply f z b w) (fun i => if i then u else x)

end Singular.Signal.Adapt.Apply
end
