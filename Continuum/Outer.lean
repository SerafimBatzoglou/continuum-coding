module

public import Continuum.Syntax

/-! # Outer sentence of the paired-bit version

The argument F is syntax for a bounded five-variable certificate check.
No predicate symbol for F occurs in the result.
-/

@[expose] public section
namespace Continuum.Language.Outer

universe u
variable {α : Type} {M : Type u}

inductive Input where
  | m | k | index | real | proof

inductive U where
  | o | m | k | listM | listK
  | collection | index | real | x | y | proofX | proofY
  deriving DecidableEq

inductive E where
  | escape | fresh | value | valueProof | code | codeProof
  deriving DecidableEq

instance : Fintype U where
  elems := {.o, .m, .k, .listM, .listK, .collection, .index, .real, .x, .y, .proofX, .proofY}
  complete a := by cases a <;> decide

instance : Fintype E where
  elems := {.escape, .fresh, .value, .valueProof, .code, .codeProof}
  complete a := by cases a <;> decide

def args {A : Type*} (m k i x w : A) : Input → A
  | .m => m
  | .k => k
  | .index => i
  | .real => x
  | .proof => w

def ask (o m k l t X i z x y w v : M) : U → M
  | .o => o
  | .m => m
  | .k => k
  | .listM => l
  | .listK => t
  | .collection => X
  | .index => i
  | .real => z
  | .x => x
  | .y => y
  | .proofX => w
  | .proofY => v

def answer (f x y w i v : M) : E → M
  | .escape => f
  | .fresh => x
  | .value => y
  | .valueProof => w
  | .code => i
  | .codeProof => v

variable (F : Matrix Input)

def graph (o m k i x w : α) : Matrix α :=
  (Matrix.ordinal i).and ((Matrix.subset x o).and (F.rename (args m k i x w)))

def sigma : PiTwo U E :=
  let a : U → U ⊕ E := Sum.inl
  let b : E → U ⊕ E := Sum.inr
  let guard := Matrix.lists (a .o) (a .m) (a .k) (a .listM) (a .listK)
  let escape := (Matrix.inj (a .m) (a .o) (b .escape)).or (Matrix.inj (a .k) (a .m) (b .escape))
  let G := graph F (a .o) (a .m) (a .k)
  let fresh := (Matrix.subset (b .fresh) (a .o)).and (Matrix.mem (b .fresh) (a .collection)).neg
  let total := (Matrix.ordinal (a .index)).imp (G (a .index) (b .value) (b .valueProof))
  let cover := (Matrix.subset (a .real) (a .o)).imp (G (b .code) (a .real) (b .codeProof))
  let unique := ((G (a .index) (a .x) (a .proofX)).and
    (G (a .index) (a .y) (a .proofY))).imp (Matrix.eq (a .x) (a .y))
  ⟨guard.imp (escape.or (fresh.and (total.and (cover.and unique))))⟩

open Checks
variable (r : M → M → Prop)

def Graph (o m k i x w : M) : Prop :=
  Ord r i ∧ Checks.Subset r x o ∧ F.eval r (args m k i x w)

theorem eval_graph (v : α → M) (o m k i x w : α) :
    (graph F o m k i x w).eval r v ↔ Graph F r (v o) (v m) (v k) (v i) (v x) (v w) := by
  have eq : v ∘ args m k i x w = args (v m) (v k) (v i) (v x) (v w) := by
    funext s
    cases s <;> rfl
  simp only [graph, Matrix.eval_and, Matrix.eval_ordinal, Matrix.eval_subset, Matrix.eval_rename,
    eq, Graph]

def Escape (o m k f : M) : Prop := Inj r m o f ∨ Inj r k m f

def Genuine (o m k l t : M) : Prop :=
  Lists r o m k l t ∧ ∀ f, ¬ Escape r o m k f

theorem eval_body (a : U → M) (b : E → M) :
    (sigma F).body.eval r (Sum.elim a b) ↔
      (Lists r (a .o) (a .m) (a .k) (a .listM) (a .listK) →
        Escape r (a .o) (a .m) (a .k) (b .escape) ∨
        ((Checks.Subset r (b .fresh) (a .o) ∧ ¬ r (b .fresh) (a .collection)) ∧
         (Ord r (a .index) → Graph F r (a .o) (a .m) (a .k) (a .index) (b .value) (b .valueProof)) ∧
         (Checks.Subset r (a .real) (a .o) →
            Graph F r (a .o) (a .m) (a .k) (b .code) (a .real) (b .codeProof)) ∧
         (Graph F r (a .o) (a .m) (a .k) (a .index) (a .x) (a .proofX) ∧
          Graph F r (a .o) (a .m) (a .k) (a .index) (a .y) (a .proofY) → a .x = a .y))) := by
  simp only [sigma, Matrix.eval_imp, Matrix.eval_lists, Matrix.eval_inj, Matrix.eval_or,
    Matrix.eval_and, Matrix.eval_subset, Matrix.eval_neg, Matrix.eval_mem, Matrix.eval_ordinal,
    Matrix.eval_eq, eval_graph, Sum.elim_inl, Sum.elim_inr, Escape]

structure Clauses (o m k : M) : Prop where
  fresh : ∀ X, ∃ x, Checks.Subset r x o ∧ ¬ r x X
  total : ∀ i, Ord r i → ∃ x w, Graph F r o m k i x w
  cover : ∀ x, Checks.Subset r x o → ∃ i w, Graph F r o m k i x w
  unique : ∀ i x y w v, Graph F r o m k i x w → Graph F r o m k i y v → x = y

/-- Unpacking the universal block at any genuinely guarded candidates. -/
theorem clauses_of_holds (h : (sigma F).holds r) {o m k l t : M} (g : Genuine r o m k l t) :
    Clauses F r o m k := by
  have get (X i z x y w v : M) :
      ∃ b : E → M, (Checks.Subset r (b .fresh) o ∧ ¬ r (b .fresh) X) ∧
        (Ord r i → Graph F r o m k i (b .value) (b .valueProof)) ∧
        (Checks.Subset r z o → Graph F r o m k (b .code) z (b .codeProof)) ∧
        (Graph F r o m k i x w ∧ Graph F r o m k i y v → x = y) := by
    obtain ⟨b, hb⟩ := h (ask o m k l t X i z x y w v)
    exact ⟨b, ((eval_body F r _ _ |>.mp hb) g.1).resolve_left (g.2 _)⟩
  constructor
  · intro X
    obtain ⟨b,hb,_⟩ := get X o o o o o o
    exact ⟨_,hb⟩
  · intro i hi
    obtain ⟨b,_,hb,_⟩ := get o i o o o o o
    exact ⟨_,_,hb hi⟩
  · intro x hx
    obtain ⟨b,_,_,hb,_⟩ := get o o x o o o o
    exact ⟨_,_,hb hx⟩
  · intro i x y w v hx hy
    obtain ⟨_,_,_,_,hb⟩ := get o i o x y w v
    exact hb ⟨hx,hy⟩

theorem holds_iff :
    (sigma F).holds r ↔ ∀ o m k l t, Genuine r o m k l t → Clauses F r o m k := by
  constructor
  · exact fun h _ _ _ _ _ => clauses_of_holds F r h
  · intro h a
    let o := a .o
    let m := a .m
    let k := a .k
    by_cases guard : Lists r o m k (a .listM) (a .listK)
    · by_cases esc : ∃ f, Escape r o m k f
      · obtain ⟨f, yes⟩ := esc
        exact ⟨fun _ => f, (eval_body F r a _).mpr fun _ => Or.inl yes⟩
      · have good := h _ _ _ _ _ ⟨guard, fun f hf => esc ⟨f,hf⟩⟩
        obtain ⟨x,hx⟩ := good.fresh (a .collection)
        have ht : ∃ y w, Ord r (a .index) → Graph F r o m k (a .index) y w := by
          by_cases hi : Ord r (a .index)
          · obtain ⟨y,w,hw⟩ := good.total _ hi
            exact ⟨y,w,fun _ => hw⟩
          · exact ⟨o,o,fun he => (hi he).elim⟩
        have hc : ∃ i v, Checks.Subset r (a .real) o → Graph F r o m k i (a .real) v := by
          by_cases hz : Checks.Subset r (a .real) o
          · obtain ⟨i,v,hv⟩ := good.cover _ hz
            exact ⟨i,v,fun _ => hv⟩
          · exact ⟨o,o,fun he => (hz he).elim⟩
        obtain ⟨y,w,hw⟩ := ht
        obtain ⟨i,v,hv⟩ := hc
        refine ⟨answer o x y w i v, (eval_body F r a _).mpr fun _ => Or.inr ⟨hx,hw,hv,?_⟩⟩
        exact fun e => good.unique _ _ _ _ _ e.1 e.2
    · exact ⟨fun _ => o, (eval_body F r a _).mpr fun bad => (guard bad).elim⟩

/-- The universal uniqueness clause and real coverage already give an
injection into the internal ordinals, without using totality. -/
theorem Clauses.embeds {o m k : M} (c : Clauses F r o m k) :
    Nonempty ({x // Checks.Subset r x o} ↪ {i // Ord r i}) := by
  choose i w hi using fun x : {x // Checks.Subset r x o} => c.cover _ x.property
  refine ⟨⟨fun x => ⟨i x, (hi x).1⟩, ?_⟩⟩
  intro x y eq
  have same : i x = i y := congrArg Subtype.val eq
  have hx := hi x
  rw [same] at hx
  exact Subtype.ext (c.unique _ _ _ _ _ hx (hi y))

end Continuum.Language.Outer
