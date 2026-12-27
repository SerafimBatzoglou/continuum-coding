import OmegaAD.TreeSyntax

/-! Bounded blocks of arbitrary fixed finite arity, with tuple variables
interpreted as simultaneous assignments. -/
noncomputable section
namespace OmegaAD.Logic
open Continuum Value
variable {Γ : Type} {C : Context Γ} {n : ℕ} {g : Guard}

abbrev Vec (X : Type) (n : ℕ) := Fin n → X

def Context.tuple (C : Context Γ) (n : ℕ) : Context (Γ × Vec I n) :=
  ⟨C.Slot ⊕ Fin n,fun a => Sum.elim (C.read a.1) a.2⟩

def Context.nums (C : Context Γ) (n : ℕ) : Context (Γ × Vec ℕ n) :=
  ⟨C.Slot ⊕ Fin n,fun a => Sum.elim (C.read a.1) (nat ∘ a.2)⟩

def Shift.tuple (C : Context Γ) (n : ℕ) : Shift C (C.tuple n) Prod.fst :=
  ⟨Sum.inl,fun _ _ => rfl⟩
def Shift.nums (C : Context Γ) (n : ℕ) : Shift C (C.nums n) Prod.fst :=
  ⟨Sum.inl,fun _ _ => rfl⟩

def squash {X : Type} (a : (Γ × X) × Vec X n) : Γ × Vec X (n+1) :=
  (a.1.1, Fin.cons a.1.2 a.2)

def reindex {α : Type} : α ⊕ Fin (n+1) → Option α ⊕ Fin n
  | .inl a => .inl (some a)
  | .inr i => Fin.cases (.inl none) Sum.inr i

def Shift.squashI (C : Context Γ) (n : ℕ) :
    Shift (C.tuple (n+1)) (C.addVar.tuple n) squash where
  map := reindex
  comm a i := by
    rcases i with i|i
    · rfl
    · cases i using Fin.cases <;> rfl

def Shift.squashN (C : Context Γ) (n : ℕ) :
    Shift (C.nums (n+1)) (C.addNat.nums n) squash where
  map := reindex
  comm a i := by
    rcases i with i|i
    · rfl
    · cases i using Fin.cases <;> rfl

theorem tuple_inf {X : Type} {L : Type} [CompleteLattice L] (f : Vec X (n+1) → L) :
    (⨅ a, ⨅ t, f (Fin.cons a t)) = ⨅ t, f t := by
  apply le_antisymm
  · apply le_iInf
    intro t
    exact iInf_le_of_le (t 0) (iInf_le_of_le (Fin.tail t) (by rw [Fin.cons_self_tail]))
  · exact le_iInf fun _ => le_iInf fun _ => iInf_le _ _

theorem tuple_empty {X : Type} {L : Type} [CompleteLattice L] (f : Vec X 0 → L) :
    f Fin.elim0 = ⨅ t, f t := by
  apply le_antisymm _ (iInf_le ..)
  exact le_iInf fun t => le_of_eq (congrArg f (Subsingleton.elim ..))

def Test.allTuple {F : ∀ w : World, Γ → Vec I n → Value w.P}
    (h : Test g (C.tuple n) fun w a => F w a.1 a.2) :
    Test g C (fun w a => ⨅ u, F w a u) := by
  induction n generalizing Γ with
  | zero =>
    let e : Shift (C.tuple 0) C (fun a => (a,Fin.elim0)) :=
      ⟨Sum.elim id Fin.elim0,fun a i => by cases i with
        | inl _ => rfl
        | inr j => exact Fin.elim0 j⟩
    exact (h.shift e).cast fun _ _ => tuple_empty _
  | succ n ih =>
    let t := ih (C := C.addVar) (F := fun w a v => F w a.1 (Fin.cons a.2 v))
      (h.shift (Shift.squashI C n))
    exact (Test.all (F := fun w a b => ⨅ v, F w a (Fin.cons b v)) t).cast
      fun _ _ => tuple_inf _

def Test.allNums {F : ∀ w : World, Γ → Vec ℕ n → Value w.P}
    (h : Test arithmetic (C.nums n) fun w a => F w a.1 a.2) :
    Test arithmetic C (fun w a => ⨅ u, F w a u) := by
  induction n generalizing Γ with
  | zero =>
    let e : Shift (C.nums 0) C (fun a => (a,Fin.elim0)) :=
      ⟨Sum.elim id Fin.elim0,fun a i => by cases i with
        | inl _ => rfl
        | inr j => exact Fin.elim0 j⟩
    exact (h.shift e).cast fun _ _ => tuple_empty _
  | succ n ih =>
    let t := ih (C := C.addNat) (F := fun w a v => F w a.1 (Fin.cons a.2 v))
      (h.shift (Shift.squashN C n))
    exact (Test.allNat (F := fun w a b => ⨅ v, F w a (Fin.cons b v)) t).cast
      fun _ _ => tuple_inf _

def Test.exNums {F : ∀ w : World, Γ → Vec ℕ n → Value w.P}
    (h : Test arithmetic (C.nums n) fun w a => F w a.1 a.2) :
    Test arithmetic C (fun w a => ⨆ u, F w a u) :=
  (Test.allNums (F := fun w a u => (F w a u)ᶜ) h.neg).neg.cast fun _ _ => by
    simp only [compl_iInf,compl_compl]

def Test.eachFin {F : ∀ w : World, Γ → Fin n → Value w.P}
    (h : ∀ i, Test g C fun w a => F w a i) :
    Test g C (fun w a => ⨅ i, F w a i) := by
  induction n with
  | zero => exact (Test.trivial g C).cast fun _ _ => by simp
  | succ n ih =>
    let t := ih (F := fun w a i => F w a i.succ) (fun i => h i.succ)
    refine ((h 0).and t).congr ?_
    intro w p _ x
    rw [inf_at,all_at,all_at]
    exact ⟨fun u i => by cases i using Fin.cases with
      | zero => exact u.1
      | succ j => exact u.2 j,
      fun v => ⟨v 0,fun j => v j.succ⟩⟩

def Fact.fin {F : Γ → Fin n → Prop} (h : ∀ i, Fact g C fun a => F a i) :
    Fact g C (fun a => ∀ i, F a i) :=
  (Test.eachFin (F := fun w a i => const w.P (F a i)) h).congr fun _ _ _ _ => all_at ..

end OmegaAD.Logic
