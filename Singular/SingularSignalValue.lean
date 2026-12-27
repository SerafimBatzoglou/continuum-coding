import SingularSignalCells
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
open StationaryName (Name)

def unique (f : Existential Input) (q : Quiz → Obj P) :=
  let b := q (.inl .b)
  let x := q (.inl .x)
  let y := q (.inl .y)
  (checked f q b x (q (.inl .w)) ⊓ checked f q b y (q (.inl .v)))ᶜ ⊔ (x =ᴮ y)

def hit (f : Existential Input) (q : Quiz → Obj P) (b w : Obj P) :=
  (q (.inl .x) ⊆ᴮ q (.inl .k))ᶜ ⊔ checked f q b (q (.inl .x)) w

def full (f : Existential Input) (q : Quiz → Obj P) (x w : Obj P) :=
  (ordinalValue (q (.inl .b)))ᶜ ⊔ checked f q (q (.inl .b)) x w

def value (f : Existential Input) (q : Quiz → Obj P) (y : Out → Obj P) :=
  (Prepared q)ᶜ ⊔
    (Ladder.exitValue (q (.inl .s)) (y (.inl .escape)) ⊔
      (((y (.inl .real) ⊆ᴮ q (.inl .o)) ⊓ (y (.inl .real) ∈ᴮ q (.inl .collection))ᶜ) ⊓
       (hit f q (y (.inl .index)) (y (.inl .witness)) ⊓
        (full f q (y (.inr false)) (y (.inr true)) ⊓ unique f q))))

theorem value_eq (f : Existential Input) (e : Quiz → Obj P) (y : Out → Obj P)
    (cap : Collects K P) (sm : Packed K (e (.inl .o))) :
    truth (compile f).body (Sum.elim e y) = value f e y := by
  rw [compile,task,truth_imp,trial_value _ _ cap sm,truth_or,Ladder.escapeValue]
  simp only [value,hit,full,unique,t_and,truth_imp,truth_ordinal,truth_sub,t_neg,t_mem,t_eq,
    read_value,Sum.elim_inl,Sum.elim_inr]
  rfl

def packed (q : Quiz → Obj P) := ∀ i, Packed K (q i)

def reply (f z b w x u : Candidates K P) : Out → Candidates K P :=
  Sum.elim (Transfer.reply f z b w) (fun i => if i then u else x)

end Singular.Signal.Sentence
end
