import SingularGuard
/-! A parameter-free Π₂ compiler for H at the first singular successor.
The supplied matrix has four local variables. Its argument is syntax only.
Coverage concerns all of H, indexed by ordinals. -/
namespace Singular
open Continuum Continuum.Language Cardinal Ordinal

inductive Ask where
  | o | s | k | u | collection | b | x | y | w | v
  deriving DecidableEq
inductive Reply where
  | escape | real | index | witness
  deriving DecidableEq
instance : Fintype Ask where
  elems := {.o,.s,.k,.u,.collection,.b,.x,.y,.w,.v}
  complete a := by cases a <;> decide
instance : Fintype Reply where
  elems := {.escape,.real,.index,.witness}
  complete a := by cases a <;> decide

inductive Slot where
  | k | b | x | w
variable {W : Type*} {α : Type}
def slots (k b x w : W) : Slot → W
  | .k => k
  | .b => b
  | .x => x
  | .w => w
def question (o s k u Y b x y w v : W) : Ask → W
  | .o => o
  | .s => s
  | .k => k
  | .u => u
  | .collection => Y
  | .b => b
  | .x => x
  | .y => y
  | .w => w
  | .v => v
def answer (f z b w : W) : Reply → W
  | .escape => f
  | .real => z
  | .index => b
  | .witness => w

def stepM (u a b : α) : Matrix α :=
  (Matrix.mem a b).and (Matrix.ex u (Matrix.listOf (some b) (some a) none))
def guardM (o s k u : α) : Matrix α :=
  let back := (Matrix.eq none (some o)).or (Matrix.ex (some s)
    (stepM (some (some u)) none (some none)))
  let forth := Matrix.ex (some s) (stepM (some (some u)) (some none) none)
  let steps := Matrix.all s ((Matrix.ordinal none).and
    ((Matrix.subset none (some k)).and (back.and forth)))
  let union := Matrix.all k (Matrix.ex (some s) (Matrix.mem (some none) none))
  (Matrix.omega o).and ((Matrix.mem o s).and (steps.and union))
def escapeM (s f : α) : Matrix α :=
  Matrix.ex s (Matrix.ex (some s) ((Matrix.mem (some none) none).and
    (Matrix.inj none (some none) (some (some f)))))
variable (F : Matrix Slot)
def reading (k b x w : α) : Matrix α :=
  (Matrix.ordinal b).and (F.rename (slots k b x w))
def body (q : Ask → α) (p : Reply → α) : Matrix α :=
  let G := reading F (q .k)
  let fresh := (Matrix.subset (p .real) (q .o)).and (Matrix.mem (p .real) (q .collection)).neg
  let hit := G (p .index) (q .x) (p .witness)
  let one := ((G (q .b) (q .x) (q .w)).and (G (q .b) (q .y) (q .v))).imp
    (Matrix.eq (q .x) (q .y))
  (guardM (q .o) (q .s) (q .k) (q .u)).imp
    ((escapeM (q .s) (p .escape)).or (fresh.and (hit.and one)))
def sentence : PiTwo Ask Reply := ⟨body F Sum.inl Sum.inr⟩

def Read (k b x w : V) : Prop := Checks.Ord mem b ∧ F.eval mem (slots k b x w)
def Emits (b x : V) := ∃ w, Read F top b x w
def Specification : Prop :=
  (∀ Y, ∃ z, Checks.Subset mem z zero ∧ ¬mem z Y) ∧
  (∀ x, ∃ b, Emits F b x) ∧
  (∀ b x y, Emits F b x → Emits F b y → x = y)

theorem body_iff (q : Ask → V) (p : Reply → V) :
    (sentence F).body.eval mem (Sum.elim q p) ↔
    (Guard mem (q .o) (q .s) (q .k) (q .u) →
      Escape mem (q .s) (p .escape) ∨
      (Checks.Subset mem (p .real) (q .o) ∧ ¬mem (p .real) (q .collection)) ∧
      Read F (q .k) (p .index) (q .x) (p .witness) ∧
      (Read F (q .k) (q .b) (q .x) (q .w) ∧ Read F (q .k) (q .b) (q .y) (q .v) →
        q .x = q .y)) := by
  have comp {α : Type} (g : α → V) (a b c d : α) :
      g ∘ slots a b c d = slots (g a) (g b) (g c) (g d) := by
    funext i
    cases i <;> rfl
  simp [sentence,body,guardM,stepM,escapeM,reading,Guard,Step,Escape,Read,comp]

theorem semantic : (sentence F).holds mem ↔ Specification F := by
  constructor
  · intro h
    obtain ⟨s,u,g,no⟩ := valid
    have replies (Y b x y w v : V) : ∃ p : Reply → V,
        (Checks.Subset mem (p .real) zero ∧ ¬mem (p .real) Y) ∧
        Read F top (p .index) x (p .witness) ∧
        (Read F top b x w ∧ Read F top b y v → x = y) := by
      obtain ⟨p,hp⟩ := h (question zero s top u Y b x y w v)
      exact ⟨p,((body_iff F _ _).mp hp g).resolve_left (no _)⟩
    refine ⟨fun Y => ?_,fun x => ?_,?_⟩
    · obtain ⟨p,hp⟩ := replies Y zero zero zero zero zero
      exact ⟨_,hp.1⟩
    · obtain ⟨p,hp⟩ := replies zero zero x zero zero zero
      exact ⟨_,_,hp.2.1⟩
    · rintro b x y ⟨w,hw⟩ ⟨v,hv⟩
      obtain ⟨_,_,_,one⟩ := replies zero b x y w v
      exact one ⟨hw,hv⟩
  · rintro ⟨fresh,hit,one⟩ q
    by_cases esc : ∃ f, Escape mem (q .s) f
    · obtain ⟨f,hf⟩ := esc
      exact ⟨answer f zero zero zero,(body_iff F _ _).mpr fun _ => Or.inl hf⟩
    obtain ⟨z,hz⟩ := fresh (q .collection)
    obtain ⟨b,w,hw⟩ := hit (q .x)
    refine ⟨answer zero z b w,(body_iff F _ _).mpr fun g => Or.inr ?_⟩
    obtain ⟨o,k⟩ := identify g (not_exists.mp esc)
    rw [o,k]
    exact ⟨hz,hw,fun h => one _ _ _ ⟨_,h.1⟩ ⟨_,h.2⟩⟩

theorem arithmetic (s : Specification F) (ν : Cardinal.{0}) (h : ℵ₀ ≤ ν) (l : ν ≤ K) :
    2 ^ ν = Order.succ K := by
  obtain ⟨fresh,hit,one⟩ := s
  have upper := via_graph (Emits F) (fun x _ => by
    obtain ⟨b,w,hb⟩ := hit x
    exact ⟨b,hb.1,w,hb⟩) one
  have lower := (fresh_iff _).mp fresh
  rw [zero_card] at lower
  exact le_antisymm ((power_le_power_left two_ne_zero l).trans upper)
    (lower.trans (power_le_power_left two_ne_zero h))

theorem actualH :
    (sentence F).holds (Rel (Height.At (ℵ_ (ω+1)))) ↔ Specification F := by
  rw [← succ_aleph,← height]
  exact semantic F

theorem plateau (h : (sentence F).holds (Rel (Height.At (ℵ_ (ω+1))))) :
    ∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ ℵ_ ω → 2 ^ ν = ℵ_ (ω+1) := by
  rw [← succ_aleph]
  exact arithmetic F ((actualH F).mp h)
end Singular
