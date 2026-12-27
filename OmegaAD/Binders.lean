import OmegaAD.PairGuard

noncomputable section
namespace OmegaAD.Logic
open Continuum Value

variable {Γ : Type} {C : Context Γ} {g : Guard} {s t : Γ → I}
namespace Test

def ball {F : ∀ w : World, Γ → I → Value w.P} {r : Γ → I → Prop}
    (h : Fact g C.addVar fun a => r a.1 a.2)
    (d : Test g C.addVar fun w a => F w a.1 a.2) :
    Test g C (fun w a => ⨅ i, ⨅ _ : r a i, F w a i) := by
  let b := Test.all (F := fun w a i => (const w.P (r a i))ᶜ ⊔ F w a i) (h.imp d)
  refine b.congr ?_
  intro w p _ a
  simp only [all_at,imp_at]
  exact ⟨fun v i t => v i p le_rfl t,fun v i q k t => Value.down _ k (v i t)⟩

def bex {F : ∀ w : World, Γ → I → Value w.P} {r : Γ → I → Prop}
    (h : Fact g C.addVar fun a => r a.1 a.2)
    (d : Test g C.addVar fun w a => F w a.1 a.2) :
    Test g C (fun w a => ⨆ i : {z // r a z}, F w a i.val) := by
  let b := Test.ex (F := fun w a i => const w.P (r a i) ⊓ F w a i) (h.and d)
  refine b.congr ?_
  intro w p _ a
  rw [some_at,some_at]
  constructor
  · intro f q k
    obtain ⟨u,l,i,r',e⟩ := f q k
    exact ⟨u,l,⟨i,r'⟩,e⟩
  · intro f q k
    obtain ⟨u,l,i,e⟩ := f q k
    exact ⟨u,l,i.val,i.property,e⟩

def boolAll {f : ∀ w : World, Γ → Bool → Value w.P}
    (h : ∀ b, Test g C (fun w a => f w a b)) :
    Test g C (fun w a => ⨅ b, f w a b) :=
  ((h false).and (h true)).congr fun _ _ _ _ =>
    (inf_at ..).trans (Iff.trans
      ⟨fun v b => by cases b; exact v.1; exact v.2,fun v => ⟨v false,v true⟩⟩
      (all_at ..).symm)

def boolEx {f : ∀ w : World, Γ → Bool → Value w.P}
    (h : ∀ b, Test g C (fun w a => f w a b)) :
    Test g C (fun w a => ⨆ b, f w a b) :=
  (boolAll (f := fun w a b => (f w a b)ᶜ) (fun b => (h b).neg)).neg.cast
    fun _ _ => by simp only [compl_iInf,compl_compl]

def constant (g : Guard) (C : Context Γ) (b : Prop) : Fact g C (fun _ => b) := by
  classical
  by_cases h : b
  · exact (trivial g C).congr (fun _ _ _ _ => iff_of_true True.intro h)
  · exact (trivial g C).neg.congr (fun _ p _ _ =>
      iff_of_false (fun e => e p le_rfl True.intro) h)

def guarded {f : Sem Γ} (t : Test paired C f) :
    Test free C (fun w x => w.guardᶜ ⊔ f w x) where
  raw := .neg (.and (guardTest free C).raw (.neg t.raw))
  sound w p _ x := by
    simp only [Raw.eval,compl_inf,compl_compl,imp_at]
    constructor
    · intro h q k a
      exact (t.sound w q a x).mp (h q k (((guardTest free C).sound w q True.intro x).mpr a))
    · intro h q k a
      have u := ((guardTest free C).sound w q True.intro x).mp a
      exact (t.sound w q u x).mpr (h q k u)
end Test

def Term.bitT (g : Guard) (C : Context Γ) (b : Bool) : Term g C (fun _ => bit b) :=
  Term.numeral g C b.toNat

def Term.markT [HasPair g] (x : Term g C s) (y : Term g C t) (b : Bool) :
    Term g C (fun a => coords.mark (s a,t a,b)) :=
  (x.ixT (y.ixT (Term.bitT g C b))).succ
end OmegaAD.Logic
