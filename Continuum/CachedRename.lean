module

public import Continuum.Syntax

/-! # Sharing the bound variables in a change of free variables

Each nested binder adds an Option to the variable type. A direct rename creates
a fresh chain of some constructors at each use of a bound variable. Instead we
map the active bound variables once per binder and look them up at leaves.
-/

@[expose] public section
namespace Continuum.Language.Matrix

inductive Scope (β : Type) : Type → Type 1
  | free {α} (f : α → β) : Scope β α
  | bind {α} (x : β) (s : Scope β α) : Scope β (Option α)

variable {α β : Type}

def Scope.lookup {β} : {α : Type} → Scope β α → α → β
  | _, .free f, i => f i
  | _, .bind x _, none => x
  | _, .bind _ s, some i => s.lookup i

def Scope.lift {β} : {α : Type} → Scope β α → Scope (Option β) α
  | _, .free f => .free (some ∘ f)
  | _, .bind x s => .bind (some x) s.lift

def Scope.under (s : Scope β α) : Scope (Option β) (Option α) := .bind none s.lift

theorem Scope.lookup_lift (s : Scope β α) (i : α) :
    s.lift.lookup i = some (s.lookup i) := by
  induction s with
  | free => rfl
  | bind _ _ ih =>
    cases i with
    | none => rfl
    | some i => exact ih i

theorem Scope.lookup_under (s : Scope β α) :
    s.under.lookup = Option.map s.lookup := by
  funext i
  cases i with
  | none => rfl
  | some i => exact s.lookup_lift i

def walk : {α β : Type} → Scope β α → Matrix α → Matrix β
  | _, _, s, .mem a b => .mem (s.lookup a) (s.lookup b)
  | _, _, s, .eq a b => .eq (s.lookup a) (s.lookup b)
  | _, _, s, .neg p => .neg (walk s p)
  | _, _, s, .and p q => .and (walk s p) (walk s q)
  | _, _, s, .all a p => .all (s.lookup a) (walk s.under p)

theorem walk_eq (s : Scope β α) (p : Matrix α) :
    walk s p = p.rename s.lookup := by
  induction p generalizing β with
  | mem => rfl
  | eq => rfl
  | neg p ih => rw [walk,rename,ih]
  | and p q ih jh => rw [walk,rename,ih,jh]
  | all a p ih => rw [walk,rename,ih,Scope.lookup_under]

def cached (f : α → β) (p : Matrix α) := walk (.free f) p

@[csimp] theorem rename_cached : @rename = @cached := by
  funext α β f p
  exact (walk_eq (.free f) p).symm

end Continuum.Language.Matrix
