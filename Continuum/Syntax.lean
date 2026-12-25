module

public import Mathlib.Data.Fintype.Basic

/-!
# Bounded syntax in the pure language of set membership

An additional bound variable is numbered by none. All earlier slots are
lifted by some. Atomic formulas contain variables only. There is no
constructor for a set parameter, a function symbol or a semantic predicate.
-/

@[expose] public section
namespace Continuum.Language

inductive Matrix : Type → Type 1 where
  | mem {α} (a b : α) : Matrix α
  | eq {α} (a b : α) : Matrix α
  | neg {α} (p : Matrix α) : Matrix α
  | and {α} (p q : Matrix α) : Matrix α
  | all {α} (a : α) (p : Matrix (Option α)) : Matrix α

universe u
variable {α β : Type} {M : Type u}

namespace Matrix

def or (p q : Matrix α) := (p.neg.and q.neg).neg
def imp (p q : Matrix α) := (p.and q.neg).neg
def ex (a : α) (p : Matrix (Option α)) := (all a p.neg).neg

def add (v : α → M) (x : M) : Option α → M
  | none => x
  | some i => v i

def eval (r : M → M → Prop) : {α : Type} → Matrix α → (α → M) → Prop
  | _, .mem a b, v => r (v a) (v b)
  | _, .eq a b, v => v a = v b
  | _, .neg p, v => ¬ p.eval r v
  | _, .and p q, v => p.eval r v ∧ q.eval r v
  | _, .all a p, v => ∀ x, r x (v a) → p.eval r (add v x)

def rename : {α β : Type} → (α → β) → Matrix α → Matrix β
  | _, _, f, .mem a b => .mem (f a) (f b)
  | _, _, f, .eq a b => .eq (f a) (f b)
  | _, _, f, .neg p => .neg (p.rename f)
  | _, _, f, .and p q => .and (p.rename f) (q.rename f)
  | _, _, f, .all a p => .all (f a) (p.rename (Option.map f))

variable (r : M → M → Prop) (v : α → M)

@[simp] theorem eval_mem (a b : α) : (mem a b).eval r v ↔ r (v a) (v b) := by rw [eval]
@[simp] theorem eval_eq (a b : α) : (eq a b).eval r v ↔ v a = v b := by rw [eval]
@[simp] theorem eval_neg (p : Matrix α) : p.neg.eval r v ↔ ¬ p.eval r v := by rw [eval]
@[simp] theorem eval_and (p q : Matrix α) :
    (p.and q).eval r v ↔ p.eval r v ∧ q.eval r v := by rw [eval]
@[simp] theorem eval_all (a : α) (p : Matrix (Option α)) :
    (all a p).eval r v ↔ ∀ x, r x (v a) → p.eval r (add v x) := by rw [eval]
@[simp] theorem eval_ex (a : α) (p : Matrix (Option α)) :
    (ex a p).eval r v ↔ ∃ x, r x (v a) ∧ p.eval r (add v x) := by simp [ex]
@[simp] theorem eval_or (p q : Matrix α) :
    (p.or q).eval r v ↔ p.eval r v ∨ q.eval r v := by
  simp only [or, eval_neg, eval_and]
  tauto
@[simp] theorem eval_imp (p q : Matrix α) :
    (p.imp q).eval r v ↔ (p.eval r v → q.eval r v) := by simp [imp]

@[simp] theorem add_none (x : M) : add v x none = x := rfl
@[simp] theorem add_some (x : M) (a : α) : add v x (some a) = v a := rfl

@[simp] theorem eval_rename (f : α → β) (p : Matrix α) (w : β → M) :
    (p.rename f).eval r w ↔ p.eval r (w ∘ f) := by
  induction p generalizing β with
  | mem => simp [rename]
  | eq => simp [rename]
  | neg p ih => simp [rename, ih]
  | and p q ih jh => simp [rename, ih, jh]
  | all a p ih =>
    have he (x : M) : add w x ∘ Option.map f = add (w ∘ f) x := by
      funext i
      cases i <;> rfl
    simp [rename, ih, he]

end Matrix

/-- The whole sentence consists of one finite universal block and one
finite existential block. Every variable in the matrix is bound. -/
structure PiTwo (U E : Type) [Fintype U] [Fintype E] where
  body : Matrix (U ⊕ E)

def PiTwo.holds {U E : Type} [Fintype U] [Fintype E]
    (φ : PiTwo U E) (r : M → M → Prop) : Prop :=
  ∀ a : U → M, ∃ b : E → M, φ.body.eval r (Sum.elim a b)

end Continuum.Language

namespace Continuum.Language
universe u
variable {α : Type} {M : Type u}

/-! Semantic counterparts of the bounded checks. -/
namespace Checks
variable (r : M → M → Prop)
def Subset (a b : M) : Prop := ∀ x, r x a → r x b
def Trans (a : M) : Prop := ∀ x, r x a → Subset r x a
def Ord (a : M) : Prop := Trans r a ∧ ∀ x, r x a → Trans r x
def Limit (a : M) : Prop := (∃ x, r x a) ∧ ∀ x, r x a → ∃ y, r y a ∧ r x y
def Omega (a : M) : Prop := Ord r a ∧ Limit r a ∧ ∀ x, r x a → ¬ Limit r x
def Duo (p x y : M) : Prop := r x p ∧ r y p ∧ ∀ z, r z p → z = x ∨ z = y
def Pair (p x y : M) : Prop :=
  (∃ a, r a p ∧ Duo r a x x) ∧ (∃ b, r b p ∧ Duo r b x y) ∧
    ∀ z, r z p → Duo r z x x ∨ Duo r z x y
def Link (f x y : M) : Prop := ∃ p, r p f ∧ Pair r p x y

/-- An injection certificate can be a total relation with disjoint fibers
over its source. Selecting one value per input gives an injection. -/
def Inj (a b f : M) : Prop :=
  (∀ x, r x a → ∃ y, r y b ∧ Link r f x y) ∧
  ∀ y, r y b → ∀ x, r x a → ∀ w, r w a → Link r f x y → Link r f w y → x = w

theorem embedding {a b f : M} (h : Inj r a b f) :
    Nonempty ({x // r x a} ↪ {y // r y b}) := by
  choose g hg rel using fun x : {x // r x a} => h.1 _ x.property
  exact ⟨⟨fun x => ⟨g x,hg x⟩, fun x w eq => Subtype.ext
    (h.2 _ (hg x) _ x.property _ w.property (rel x)
      (by rw [show g x = g w from congrArg Subtype.val eq]; exact rel w))⟩⟩

def ListOf (a b l : M) : Prop := ∀ x, r x a → ∃ f, r f l ∧ Inj r x b f
def Lists (o m k l t : M) : Prop :=
  Omega r o ∧ Ord r m ∧ Ord r k ∧ r o m ∧ r m k ∧ ListOf r m o l ∧ ListOf r k m t

end Checks

namespace Matrix

def subset (a b : α) : Matrix α := all a (mem none (some b))
def trans (a : α) : Matrix α := all a (subset none (some a))
def ordinal (a : α) : Matrix α := (trans a).and (all a (trans none))
def limit (a : α) : Matrix α :=
  (ex a (eq none none)).and (all a (ex (some a) (mem (some none) none)))
def omega (a : α) : Matrix α :=
  (ordinal a).and ((limit a).and (all a (limit none).neg))
def duo (p x y : α) : Matrix α :=
  (mem x p).and ((mem y p).and (all p ((eq none (some x)).or (eq none (some y)))))
def pair (p x y : α) : Matrix α :=
  let one := duo none (some x) (some x)
  let two := duo none (some x) (some y)
  (ex p one).and ((ex p two).and (all p (one.or two)))
def link (f x y : α) : Matrix α := ex f (pair none (some x) (some y))
def inj (a b f : α) : Matrix α :=
  let f' := some (some (some f))
  (all a (ex (some b) (link (some (some f)) (some none) none))).and
    (all b (all (some a) (all (some (some a))
      ((link f' (some none) (some (some none))).imp
        ((link f' none (some (some none))).imp (eq (some none) none))))))
def listOf (a b l : α) : Matrix α :=
  all a (ex (some l) (inj (some none) (some (some b)) none))
def lists (o m k l t : α) : Matrix α :=
  (omega o).and ((ordinal m).and ((ordinal k).and ((mem o m).and
    ((mem m k).and ((listOf m o l).and (listOf k m t))))))

variable (r : M → M → Prop) (v : α → M)
@[simp] theorem eval_subset (a b : α) :
    (subset a b).eval r v ↔ Checks.Subset r (v a) (v b) := by simp [subset, Checks.Subset]
@[simp] theorem eval_trans (a : α) :
    (trans a).eval r v ↔ Checks.Trans r (v a) := by simp [trans, Checks.Trans]
@[simp] theorem eval_ordinal (a : α) :
    (ordinal a).eval r v ↔ Checks.Ord r (v a) := by simp [ordinal, Checks.Ord]
@[simp] theorem eval_limit (a : α) :
    (limit a).eval r v ↔ Checks.Limit r (v a) := by simp [limit, Checks.Limit]
@[simp] theorem eval_omega (a : α) :
    (omega a).eval r v ↔ Checks.Omega r (v a) := by simp [omega, Checks.Omega]
@[simp] theorem eval_duo (p x y : α) :
    (duo p x y).eval r v ↔ Checks.Duo r (v p) (v x) (v y) := by simp [duo, Checks.Duo]
@[simp] theorem eval_pair (p x y : α) :
    (pair p x y).eval r v ↔ Checks.Pair r (v p) (v x) (v y) := by simp [pair, Checks.Pair]
@[simp] theorem eval_link (f x y : α) :
    (link f x y).eval r v ↔ Checks.Link r (v f) (v x) (v y) := by simp [link, Checks.Link]
@[simp] theorem eval_inj (a b f : α) :
    (inj a b f).eval r v ↔ Checks.Inj r (v a) (v b) (v f) := by simp [inj, Checks.Inj]
@[simp] theorem eval_listOf (a b l : α) :
    (listOf a b l).eval r v ↔ Checks.ListOf r (v a) (v b) (v l) := by simp [listOf, Checks.ListOf]
@[simp] theorem eval_lists (o m k l t : α) :
    (lists o m k l t).eval r v ↔ Checks.Lists r (v o) (v m) (v k) (v l) (v t) := by
  simp [lists, Checks.Lists]

end Matrix
end Continuum.Language
