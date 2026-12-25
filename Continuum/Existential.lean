module

public import Continuum.CachedRename
public import Continuum.Interpretation

/-! # Compiling existential checks to one bounded witness

The witness for a conjunction or an existential quantifier is a small
container. Under bounded universal quantification it stores one successful
certificate per member of the input set. Nothing requires the container
to be unique or to exclude irrelevant data.
-/

@[expose] public section
namespace Continuum.Language
open Hereditary Continuum.Language.Matrix

structure Existential (α : Type) where
  check : Matrix (Option α)

namespace Existential
variable {α β : Type}

def holds (p : Existential α) (v : α → H) : Prop :=
  ∃ w : H, p.check.eval mem (add v w)

def fromBounded (p : Matrix α) : Existential α := ⟨p.rename some⟩

def rename (f : α → β) (p : Existential α) : Existential β := ⟨p.check.rename (Option.map f)⟩

def skip : Option α → Option (Option α)
  | none => none
  | some a => some (some a)

def inside (p : Existential α) : Matrix (Option α) :=
  Matrix.ex none (p.check.rename skip)

def and (p q : Existential α) : Existential α := ⟨p.inside.and q.inside⟩

def or (p q : Existential α) : Existential α := ⟨p.check.or q.check⟩

def skipTwo : Option (Option α) → Option (Option (Option α))
  | none => none
  | some none => some none
  | some (some a) => some (some (some a))

def request (p : Existential (Option α)) : Matrix (Option (Option α)) :=
  Matrix.ex (some none) (p.check.rename skipTwo)

def ex (p : Existential (Option α)) : Existential α := ⟨Matrix.ex none p.request⟩

def all (a : α) (p : Existential (Option α)) : Existential α :=
  ⟨Matrix.all (some a) p.request⟩

variable (v : α → H)

@[simp] theorem holds_fromBounded (p : Matrix α) :
    (fromBounded p).holds v ↔ p.eval mem v := by
  have h (w : H) : add v w ∘ some = v := rfl
  simp only [holds, fromBounded, eval_rename, h]
  exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨O,h⟩⟩

@[simp] theorem holds_rename (f : α → β) (p : Existential α) (w : β → H) :
    (p.rename f).holds w ↔ p.holds (w ∘ f) := by
  have h (x) : add w x ∘ Option.map f = add (w ∘ f) x := by
    funext i
    cases i <;> rfl
  simp [holds, rename, h]

private theorem inside_iff (p : Existential α) (w : H) :
    p.inside.eval mem (add v w) ↔ ∃ u, mem u w ∧ p.check.eval mem (add v u) := by
  have h (u) : add (add v w) u ∘ skip = add v u := by
    funext i
    cases i <;> rfl
  simp [inside, h]

@[simp] theorem holds_and (p q : Existential α) :
    (p.and q).holds v ↔ p.holds v ∧ q.holds v := by
  simp only [holds, and, Matrix.eval_and, inside_iff]
  constructor
  · rintro ⟨_,⟨x,_,hx⟩,⟨y,_,hy⟩⟩
    exact ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    have h := duo_valid x y
    exact ⟨duo x y,⟨x,h.1,hx⟩,⟨y,h.2.1,hy⟩⟩

@[simp] theorem holds_or (p q : Existential α) :
    (p.or q).holds v ↔ p.holds v ∨ q.holds v := by
  simp only [holds, or, Matrix.eval_or, exists_or]

private theorem request_iff (p : Existential (Option α)) (w x : H) :
    p.request.eval mem (add (add v w) x) ↔
      ∃ u, mem u w ∧ p.check.eval mem (add (add v x) u) := by
  have h (u) : add (add (add v w) x) u ∘ skipTwo = add (add v x) u := by
    funext i
    rcases i with _ | (_ | a) <;> rfl
  simp [request, h]

@[simp] theorem holds_ex (p : Existential (Option α)) :
    (ex p).holds v ↔ ∃ x, p.holds (add v x) := by
  simp only [holds, ex, Matrix.eval_ex, add_none, request_iff]
  constructor
  · rintro ⟨_,x,_,u,_,h⟩
    exact ⟨x,u,h⟩
  · rintro ⟨x,u,h⟩
    have d := duo_valid x u
    exact ⟨duo x u,x,d.1,u,d.2.1,h⟩

@[simp] theorem holds_all (a : α) (p : Existential (Option α)) :
    (all a p).holds v ↔ ∀ x, mem x (v a) → p.holds (add v x) := by
  simp only [holds, all, Matrix.eval_all, add_some, request_iff]
  constructor
  · rintro ⟨_,h⟩ x hx
    obtain ⟨u,_,hu⟩ := h _ hx
    exact ⟨u,hu⟩
  · intro h
    choose f hf using fun i : Idx (v a) => h _ (index (v a) i).property
    obtain ⟨w,hw⟩ := collect f (small _)
    refine ⟨w, ?_⟩
    intro x hx
    obtain ⟨i,hi⟩ := (index (v a)).surjective ⟨x,hx⟩
    exact ⟨f i,(hw _).mpr ⟨i,rfl⟩,by simpa [hi] using hf i⟩

end Existential
end Continuum.Language
