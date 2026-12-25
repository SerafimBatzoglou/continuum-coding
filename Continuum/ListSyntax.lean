module

public import Continuum.CardinalLists

/-! # Expanding the finite lists and escape tests into bounded formulas -/

@[expose] public section
namespace Continuum.FiniteHeight
open Language

variable {α : Type} {W : Type 1} {m : ℕ}

def every (z : α) : {n : ℕ} → (Fin n → Matrix α) → Matrix α
  | 0, _ => Matrix.eq z z
  | _+1, p => (p 0).and (every z (fun i => p i.succ))

theorem every_eval (r : W → W → Prop) (v : α → W) (z : α)
    {n} (p : Fin n → Matrix α) :
    (every z p).eval r v ↔ ∀ i, (p i).eval r v := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every,Matrix.eval_and,ih]
    exact ⟨fun ⟨h,g⟩ i => Fin.cases h g i,fun h => ⟨h 0,fun i => h i.succ⟩⟩

def check (a : Fin (m+1) → α) (l : Fin m → α) : Matrix α :=
  (Matrix.omega (a 0)).and (every (a 0) fun i : Fin m =>
    (Matrix.ordinal (a i.succ)).and ((Matrix.mem (a i.castSucc) (a i.succ)).and
      (Matrix.listOf (a i.succ) (a i.castSucc) (l i))))

def escape (a : Fin (m+1) → α) (f : α) : Matrix α :=
  (every (a 0) fun i : Fin m => (Matrix.inj (a i.succ) (a i.castSucc) f).neg).neg

theorem check_eval (r : W → W → Prop) (v : α → W) (a : Fin (m+1) → α) (l : Fin m → α) :
    (check a l).eval r v ↔ Lists r (v ∘ a) (v ∘ l) := by
  simp only [check,Matrix.eval_and,Matrix.eval_omega,every_eval,Matrix.eval_ordinal,
    Matrix.eval_mem,Matrix.eval_listOf]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.first,h.next⟩⟩

theorem escape_eval (r : W → W → Prop) (v : α → W) (a : Fin (m+1) → α) (f : α) :
    (escape a f).eval r v ↔ Escape r (v ∘ a) (v f) := by
  simp only [escape,Matrix.eval_neg,every_eval,Matrix.eval_inj,not_forall,not_not]
  rfl

theorem lists_inV {a : Fin (m+1) → V m} {l : Fin m → V m} :
    Lists mem a l ↔ Lists belongs (Subtype.val ∘ a) (Subtype.val ∘ l) := by
  let v : Fin (m+1) ⊕ Fin m → V m := Sum.elim a l
  let p := check (m := m) Sum.inl Sum.inr
  have eq := p.absolute (closed m) v
  unfold p at eq
  rw [check_eval,check_eval] at eq
  exact eq

end Continuum.FiniteHeight
