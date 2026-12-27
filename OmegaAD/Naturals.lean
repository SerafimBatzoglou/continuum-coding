import OmegaAD.ArithmeticSyntax

noncomputable section
namespace OmegaAD.Logic
open Continuum Value Pattern Language
open Language.Matrix (add)
variable {Γ : Type} {C : Context Γ} {g : Guard} {s t : Γ → ℕ}

def Context.addNat (C : Context Γ) : Context (Γ × ℕ) :=
  ⟨Option C.Slot,fun x => add (C.read x.1) (nat x.2)⟩

def Shift.natStep (C : Context Γ) : Shift C C.addNat Prod.fst := ⟨some,fun _ _ => rfl⟩

def Term.nup {a : Γ → I} (x : Term g C a) : Term g C.addNat (a ∘ Prod.fst) :=
  x.shift (.natStep C)

def Term.number (g : Guard) (C : Context Γ) :
    Term g C.addNat (fun x => nat x.2) :=
  Ref.term (g := g) (C := C.addNat) ⟨none,fun _ => rfl⟩

def Test.allNat {F : ∀ w : World, Γ → ℕ → Value w.P}
    (t : Test arithmetic C.addNat fun w x => F w x.1 x.2) :
    Test arithmetic C (fun w x => ⨅ i, F w x i) where
  raw := .all (.neg (.and (.mem (.u .finite) none) (.neg t.raw)))
  sound w p ok x := by
    rw [Raw.eval.eq_def,all_at,all_at]
    simp only [Raw.eval,compl_inf,compl_compl,imp_at,Matrix.add_none]
    constructor
    · intro h n
      exact (t.sound w p ok (x,n)).mp
        (h (nat n) p le_rfl ((Pack.natural ok.2 _).mpr ⟨n,rfl⟩))
    · intro h a q k e
      have u := arithmetic.down k ok
      obtain ⟨n,rfl⟩ := (Pack.natural u.2 _).mp e
      exact (t.sound w q u (x,n)).mpr (Value.down _ k (h n))

def Test.exNat {F : ∀ w : World, Γ → ℕ → Value w.P}
    (t : Test arithmetic C.addNat fun w x => F w x.1 x.2) :
    Test arithmetic C (fun w x => ⨆ i, F w x i) :=
  (allNat (F := fun w x i => (F w x i)ᶜ) t.neg).neg.cast fun _ _ => by
    simp only [compl_iInf,compl_compl]

def Term.slotT [HasPair g] (x : Term g C (fun a => nat (s a)))
    (y : Term g C (fun a => nat (t a))) :
    Term g C (fun a => nat (slot (s a) (t a))) := by
  have h : (fun a => nat (slot (s a) (t a))) = fun a => ix (nat (s a)) (nat (t a)) :=
    funext fun _ => (slot_spec ..).symm
  rw [h]
  exact x.ixT y

def Term.nsucc (x : Term g C (fun a => nat (s a))) :
    Term g C (fun a => nat (s a + 1)) := by
  have h : (fun a => nat (s a + 1)) = fun a => inc (nat (s a)) :=
    funext fun _ => nat_succ _
  rw [h]
  exact x.succ

def Term.nplus (x : Term g C (fun a => nat (s a))) (k : ℕ) :
    Term g C (fun a => nat (k + s a)) := by
  have h : (fun a => nat (k + s a)) = fun a => nat (s a + k) :=
    funext fun _ => congrArg nat (Nat.add_comm _ _)
  rw [h]
  clear h
  induction k with
  | zero => exact x
  | succ k ih => exact Term.nsucc (s := fun a => s a + k) ih

end OmegaAD.Logic
