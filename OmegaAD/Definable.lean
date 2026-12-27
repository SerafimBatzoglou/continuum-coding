import OmegaAD.RawTruth

/-! Compositional certificates that produce actual bounded formulas, with
semantics below any condition satisfying the local guard. -/
noncomputable section
namespace OmegaAD.Logic
open Continuum Language Value
open Language.Matrix (add)

structure Guard where
  holds : ∀ w : World, w.P → Prop
  down : ∀ {w : World} {p q : w.P}, q ≤ p → holds w p → holds w q

def free : Guard where
  holds _ _ := True
  down _ _ := trivial

structure Context (Γ : Type) where
  Slot : Type
  read : Γ → Slot → I

variable {Γ Δ Θ : Type} {C : Context Γ} {B : Context Δ} {D : Context Θ}

def initial : Context Unit := ⟨Empty,fun _ => Empty.elim⟩
def Context.addVar (C : Context Γ) : Context (Γ × I) :=
  ⟨Option C.Slot,fun x => add (C.read x.1) x.2⟩

structure Shift (C : Context Γ) (B : Context Δ) (π : Δ → Γ) where
  map : C.Slot → B.Slot
  comm : ∀ y i, B.read y (map i) = C.read (π y) i

def Shift.refl (C : Context Γ) : Shift C C id := ⟨id,fun _ _ => rfl⟩
def Shift.step (C : Context Γ) : Shift C C.addVar Prod.fst := ⟨some,fun _ _ => rfl⟩
def Shift.comp {π : Δ → Γ} {τ : Θ → Δ} (h : Shift C B π) (k : Shift B D τ) :
    Shift C D (π ∘ τ) := ⟨k.map ∘ h.map,fun z i => (k.comm z (h.map i)).trans (h.comm (τ z) i)⟩

abbrev Sem (Γ : Type) := ∀ w : World, Γ → Value w.P

structure Test (g : Guard) (C : Context Γ) (f : Sem Γ) where
  raw : Raw C.Slot
  sound : ∀ (w : World) (p : w.P), g.holds w p → ∀ x,
    (raw.eval w (C.read x)).atCond p ↔ (f w x).atCond p

structure Ref (C : Context Γ) (f : Γ → I) where
  slot : C.Slot
  eq : ∀ x, C.read x slot = f x

def Ref.last (C : Context Γ) : Ref C.addVar Prod.snd := ⟨none,fun _ => rfl⟩
def Ref.shift {π : Δ → Γ} {s : Γ → I} (x : Ref C s) (h : Shift C B π) : Ref B (s ∘ π) :=
  ⟨h.map x.slot,fun y => (h.comm y _).trans (x.eq _)⟩
def Ref.up {s : Γ → I} (x : Ref C s) : Ref C.addVar (s ∘ Prod.fst) := x.shift (.step C)

variable {g : Guard} {f h : Sem Γ}
namespace Test
def shift {π : Δ → Γ} (t : Test g C f) (e : Shift C B π) :
    Test g B (fun w y => f w (π y)) where
  raw := t.raw.rename e.map
  sound w p ok y := by
    rw [Raw.rename_eval,show B.read y ∘ e.map = C.read (π y) from funext (e.comm y)]
    exact t.sound w p ok (π y)

def up (t : Test g C f) : Test g C.addVar (fun w x => f w x.1) :=
  t.shift (.step C)

def congr (t : Test g C f) (e : ∀ w p, g.holds w p → ∀ x, (f w x).atCond p ↔ (h w x).atCond p) :
    Test g C h :=
  ⟨t.raw,fun w p ok x => (t.sound w p ok x).trans (e w p ok x)⟩

def cast (t : Test g C f) (e : ∀ w x, f w x = h w x) : Test g C h :=
  t.congr fun w _ _ x => by rw [e]

def neg (t : Test g C f) : Test g C (fun w x => (f w x)ᶜ) where
  raw := .neg t.raw
  sound w p ok x := by
    rw [Raw.eval]
    exact ⟨fun a q l u => a q l ((t.sound w q (g.down l ok) x).mpr u),
      fun a q l u => a q l ((t.sound w q (g.down l ok) x).mp u)⟩

def and (t : Test g C f) (s : Test g C h) : Test g C (fun w x => f w x ⊓ h w x) where
  raw := .and t.raw s.raw
  sound w p ok x := by
    rw [Raw.eval,inf_at,inf_at,t.sound w p ok x,s.sound w p ok x]

def or (t : Test g C f) (s : Test g C h) : Test g C (fun w x => f w x ⊔ h w x) :=
  (t.neg.and s.neg).neg.cast fun _ _ => by rw [compl_inf,compl_compl,compl_compl]

def imp (t : Test g C f) (s : Test g C h) : Test g C (fun w x => (f w x)ᶜ ⊔ h w x) :=
  t.neg.or s

def bi (t : Test g C f) (s : Test g C h) : Test g C (fun w x => Forcing.bi (f w x) (h w x)) :=
  (t.imp s).and (s.imp t)

def all {F : ∀ w : World, Γ → I → Value w.P}
    (t : Test g C.addVar fun w x => F w x.1 x.2) :
    Test g C (fun w x => ⨅ i, F w x i) where
  raw := .all t.raw
  sound w p ok x := by
    rw [Raw.eval.eq_def,all_at,all_at]
    exact forall_congr' (fun i => t.sound w p ok (x,i))

def ex {F : ∀ w : World, Γ → I → Value w.P}
    (t : Test g C.addVar fun w x => F w x.1 x.2) :
    Test g C (fun w x => ⨆ i, F w x i) :=
  (all (F := fun w x i => (F w x i)ᶜ) t.neg).neg.cast fun _ _ => by
    simp only [compl_iInf,compl_compl]

def trivial (g : Guard) (C : Context Γ) : Test g C (fun _ _ => ⊤) where
  raw := .all (.eq none none)
  sound w p _ x := by
    rw [Raw.eval.eq_def,all_at]
    exact iff_of_true (fun _ => rfl) True.intro

end Test

namespace Ref
variable {s t : Γ → I}
def eqT (x : Ref C s) (y : Ref C t) : Test g C (fun w a => const w.P (s a = t a)) where
  raw := .eq x.slot y.slot
  sound w p _ a := by rw [Raw.eval,x.eq,y.eq]
def lt (x : Ref C s) (y : Ref C t) : Test g C (fun w a => const w.P (s a < t a)) where
  raw := .lt x.slot y.slot
  sound w p _ a := by rw [Raw.eval,x.eq,y.eq]
def mem (x : Ref C s) (R : Port) : Test g C (fun w a => w.unary R (s a)) where
  raw := .mem R x.slot
  sound w p _ a := by rw [Raw.eval,x.eq]
def link (x : Ref C s) (R : Port) (y : Ref C t) :
    Test g C (fun w a => w.binary R (s a) (t a)) where
  raw := .link R x.slot y.slot
  sound w p _ a := by rw [Raw.eval,x.eq,y.eq]
end Ref
end OmegaAD.Logic
