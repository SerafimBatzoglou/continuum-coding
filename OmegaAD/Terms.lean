import OmegaAD.Definable

/-! A definable ordinal term is a *bounded* graph at every extension of
the variable context. A use of a term expands to bounded quantification. -/
noncomputable section
namespace OmegaAD.Logic
open Continuum Language Value
variable {Γ Δ Θ : Type} {C : Context Γ} {B : Context Δ} {D : Context Θ}
    {g : Guard} {s t : Γ → I}

abbrev Fact (g : Guard) (C : Context Γ) (r : Γ → Prop) :=
  Test g C (fun w a => const w.P (r a))

structure Term (g : Guard) (C : Context Γ) (s : Γ → I) where
  graph : ∀ {Δ} {B : Context Δ} {π : Δ → Γ}, Shift C B π →
    ∀ {t : Δ → I}, Ref B t → Fact g B (fun a => t a = s (π a))

def Ref.term (x : Ref C s) : Term g C s :=
  { graph := fun {_} {_} {_} h {_} y => y.eqT (x.shift h) }

namespace Term

def shift {π : Δ → Γ} (x : Term g C s) (h : Shift C B π) : Term g B (s ∘ π) where
  graph k := x.graph (h.comp k)

def up (x : Term g C s) : Term g C.addVar (s ∘ Prod.fst) := x.shift (.step C)

def last (g : Guard) (C : Context Γ) : Term g C.addVar Prod.snd := (Ref.last C).term

def bind (x : Term g C s) {f : ∀ w : World, Γ → I → Value w.P}
    (body : Test g C.addVar fun w a => f w a.1 a.2) :
    Test g C (fun w a => f w a (s a)) := by
  have eq := x.graph (.step C) (Ref.last C)
  let T := Test.ex (F := fun w a i => const w.P (i = s a) ⊓ f w a i) (eq.and body)
  refine T.congr ?_
  intro w p _ a
  rw [some_at]
  constructor
  · intro h
    apply Value.regular
    intro q l
    obtain ⟨r,m,i,u,k⟩ := h q l
    change i = s a at u
    exact ⟨r,m,u ▸ k⟩
  · exact fun h q l => ⟨q,le_rfl,s a,rfl,Value.down _ l h⟩

def eqT (x : Term g C s) (y : Term g C t) : Fact g C (fun a => s a = t a) :=
  x.bind (f := fun w a i => const w.P (i = t a)) (y.graph (.step C) (Ref.last C))

def lt (x : Term g C s) (y : Term g C t) : Fact g C (fun a => s a < t a) :=
  x.bind (f := fun w a i => const w.P (i < t a))
    (y.up.bind (f := fun w a i => const w.P (a.2 < i)) ((Ref.last C).up.lt (Ref.last _)))

def mem (x : Term g C s) (R : Port) : Test g C (fun w a => w.unary R (s a)) :=
  x.bind (f := fun w _ i => w.unary R i) ((Ref.last C).mem R)

def link (x : Term g C s) (R : Port) (y : Term g C t) :
    Test g C (fun w a => w.binary R (s a) (t a)) :=
  x.bind (f := fun w a i => w.binary R i (t a))
    (y.up.bind (f := fun w a i => w.binary R a.2 i)
      ((Ref.last C).up.link R (Ref.last _)))
end Term

namespace Fact
variable {r u : Γ → Prop}

def both (h : Fact g C r) (k : Fact g C u) : Fact g C (fun a => r a ∧ u a) :=
  (h.and k).congr (fun _ _ _ _ => Iff.rfl)

def not (h : Fact g C r) : Fact g C (fun a => ¬r a) :=
  h.neg.congr fun _ _ _ _ => ⟨fun v => v _ le_rfl,fun v _ _ => v⟩

def implies (h : Fact g C r) (k : Fact g C u) : Fact g C (fun a => r a → u a) :=
  (h.imp k).congr fun _ _ _ _ => (imp_at ..).trans
    ⟨fun v => v _ le_rfl,fun v _ _ => v⟩

def either (h : Fact g C r) (k : Fact g C u) : Fact g C (fun a => r a ∨ u a) :=
  (h.or k).congr fun _ _ _ _ =>
    ⟨fun v => let ⟨_,_,x⟩ := v _ le_rfl; x, fun v p _ => ⟨p,le_rfl,v⟩⟩

def iffT (h : Fact g C r) (k : Fact g C u) : Fact g C (fun a => r a ↔ u a) :=
  (both (implies h k) (implies k h)).congr fun _ _ _ _ => ⟨fun v => ⟨v.1,v.2⟩,fun v => ⟨v.mp,v.mpr⟩⟩

def each {F : Γ → I → Prop} (h : Fact g C.addVar fun a => F a.1 a.2) :
    Fact g C (fun a => ∀ i, F a i) :=
  (Test.all (F := fun w a i => const w.P (F a i)) h).congr fun _ _ _ _ => all_at ..

def some {F : Γ → I → Prop} (h : Fact g C.addVar fun a => F a.1 a.2) :
    Fact g C (fun a => ∃ i, F a i) :=
  (Test.ex (F := fun w a i => const w.P (F a i)) h).congr fun _ _ _ _ =>
    (some_at ..).trans ⟨fun v => let ⟨_,_,x⟩ := v _ le_rfl; x,
      fun v p _ => ⟨p,le_rfl,v⟩⟩

def change (h : Fact g C r) (e : ∀ a, r a ↔ u a) : Fact g C u :=
  h.congr fun _ _ _ a => e a

end Fact
end OmegaAD.Logic
