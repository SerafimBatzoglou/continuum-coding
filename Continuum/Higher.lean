module

public import Continuum.Plateau

/-! # Interpreting the same existential compiler at every finite successor -/

@[expose] public section
namespace Continuum.Language
open FiniteHeight Continuum.Language.Matrix

namespace Existential
variable {α β : Type} {m : ℕ}

def holdsAt (p : Existential α) (v : α → V m) : Prop :=
  ∃ w, p.check.eval FiniteHeight.mem (add v w)

variable (v : α → V m)

@[simp] theorem holdsAt_fromBounded (p : Matrix α) :
    (fromBounded p).holdsAt v ↔ p.eval FiniteHeight.mem v := by
  have h (w : V m) : add v w ∘ some = v := rfl
  simp only [holdsAt, fromBounded, eval_rename, h]
  exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨top m,h⟩⟩

@[simp] theorem holdsAt_rename (f : α → β) (p : Existential α) (w : β → V m) :
    (p.rename f).holdsAt w ↔ p.holdsAt (w ∘ f) := by
  have h (x) : add w x ∘ Option.map f = add (w ∘ f) x := by
    funext i
    cases i <;> rfl
  simp [holdsAt, rename, h]

private theorem insideAt_iff (p : Existential α) (w : V m) :
    p.inside.eval FiniteHeight.mem (add v w) ↔ ∃ u, FiniteHeight.mem u w ∧ p.check.eval FiniteHeight.mem (add v u) := by
  have h (u) : add (add v w) u ∘ skip = add v u := by
    funext i
    cases i <;> rfl
  simp [inside, h]

@[simp] theorem holdsAt_and (p q : Existential α) :
    (p.and q).holdsAt v ↔ p.holdsAt v ∧ q.holdsAt v := by
  simp only [holdsAt, and, Matrix.eval_and, insideAt_iff]
  constructor
  · rintro ⟨_,⟨x,_,hx⟩,⟨y,_,hy⟩⟩
    exact ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    have h := duo_valid x y
    exact ⟨duo x y,⟨x,h.1,hx⟩,⟨y,h.2.1,hy⟩⟩

@[simp] theorem holdsAt_or (p q : Existential α) :
    (p.or q).holdsAt v ↔ p.holdsAt v ∨ q.holdsAt v := by
  simp only [holdsAt, or, Matrix.eval_or, exists_or]

private theorem requestAt_iff (p : Existential (Option α)) (w x : V m) :
    p.request.eval FiniteHeight.mem (add (add v w) x) ↔
      ∃ u, FiniteHeight.mem u w ∧ p.check.eval FiniteHeight.mem (add (add v x) u) := by
  have h (u) : add (add (add v w) x) u ∘ skipTwo = add (add v x) u := by
    funext i
    rcases i with _ | (_ | a) <;> rfl
  simp [request, h]

@[simp] theorem holdsAt_ex (p : Existential (Option α)) :
    (ex p).holdsAt v ↔ ∃ x, p.holdsAt (add v x) := by
  simp only [holdsAt, ex, Matrix.eval_ex, add_none, requestAt_iff]
  constructor
  · rintro ⟨_,x,_,u,_,h⟩
    exact ⟨x,u,h⟩
  · rintro ⟨x,u,h⟩
    have d := duo_valid x u
    exact ⟨duo x u,x,d.1,u,d.2.1,h⟩

@[simp] theorem holdsAt_all (a : α) (p : Existential (Option α)) :
    (all a p).holdsAt v ↔ ∀ x, FiniteHeight.mem x (v a) → p.holdsAt (add v x) := by
  simp only [holdsAt, all, Matrix.eval_all, add_some, requestAt_iff]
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
