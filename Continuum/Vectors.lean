module

public import Continuum.ListSyntax

/-! # Finite blocks of bounded existential quantifiers -/

@[expose] public section
namespace Continuum.Language.Matrix

variable {α : Type} {n : ℕ} {W : Type 1}

def shiftVec : (α ⊕ Fin (n+1)) → (Option α ⊕ Fin n)
  | .inl a => .inl (some a)
  | .inr i => Fin.cases (.inl none) (fun j => .inr j) i

def vec : {n : ℕ} → {α : Type} → α → Matrix (α ⊕ Fin n) → Matrix α
  | 0, _, _, p => p.rename (Sum.elim id Fin.elim0)
  | _+1, _, b, p => Matrix.ex b (vec (some b) (p.rename shiftVec))

theorem eval_vec (R : W → W → Prop) (v : α → W) (b : α) (p : Matrix (α ⊕ Fin n)) :
    (vec b p).eval R v ↔
      ∃ f : Fin n → W, (∀ i, R (f i) (v b)) ∧ p.eval R (Sum.elim v f) := by
  induction n generalizing α with
  | zero =>
    have eq (f : Fin 0 → W) : v ∘ Sum.elim id Fin.elim0 = Sum.elim v f := by
      funext i
      rcases i with _|j
      · rfl
      · exact Fin.elim0 j
    rw [vec,eval_rename]
    exact ⟨fun h => ⟨Fin.elim0,fun i => Fin.elim0 i,(eq Fin.elim0) ▸ h⟩,
      fun ⟨f,_,h⟩ => by rw [eq f]; exact h⟩
  | succ n ih =>
    have eq (x : W) (f : Fin n → W) :
        Sum.elim (add v x) f ∘ shiftVec = Sum.elim v (Fin.cons x f) := by
      funext t
      rcases t with a | i
      · rfl
      · cases i using Fin.cases <;> rfl
    simp only [vec,eval_ex,ih,add_some,eval_rename,eq]
    constructor
    · rintro ⟨x,h,f,hf,ok⟩
      exact ⟨Fin.cons x f,fun i => Fin.cases h hf i,ok⟩
    · rintro ⟨f,hf,ok⟩
      exact ⟨f 0,hf 0,Fin.tail f,fun i => hf i.succ, by rwa [Fin.cons_self_tail]⟩

end Continuum.Language.Matrix
