module

public import Continuum.CachedRename
public import Continuum.TagsSyntax
public import Continuum.Plateau

/-!
# The six-clause parameter-free Π₂ construction of Section 2

The supplied graph matrix has slots for the finite list of cardinal
arguments and four more for the index, subset, bit and certificate.
All type checks are included by the constructor.
-/

@[expose] public section
namespace Continuum.FiniteHeight.Template
open Language

inductive Input where
  | index | x | bit | proof
  deriving DecidableEq

inductive Ask where
  | collection | index | x | d | w | y | e | u | club
  deriving DecidableEq

inductive Reply where
  | escape | fresh | x | d | w | index | e | u | club
  deriving DecidableEq

instance : Fintype Ask where
  elems := {.collection,.index,.x,.d,.w,.y,.e,.u,.club}
  complete a := by cases a <;> decide

instance : Fintype Reply where
  elems := {.escape,.fresh,.x,.d,.w,.index,.e,.u,.club}
  complete a := by cases a <;> decide

abbrev Params (m : ℕ) := Fin (m+1) ⊕ Input
abbrev U (m : ℕ) := Fin (m+1) ⊕ Fin m ⊕ Ask

variable {m : ℕ} {A : Type*} {α : Type} {W : Type 1}

def args (a : Fin (m+1) → A) (i x d w : A) : Params m → A
  | .inl j => a j
  | .inr .index => i
  | .inr .x => x
  | .inr .bit => d
  | .inr .proof => w

def ask (Y b x d w y e u c : A) : Ask → A
  | .collection => Y
  | .index => b
  | .x => x
  | .d => d
  | .w => w
  | .y => y
  | .e => e
  | .u => u
  | .club => c

def reply (f z x d w b e u c : A) : Reply → A
  | .escape => f
  | .fresh => z
  | .x => x
  | .d => d
  | .w => w
  | .index => b
  | .e => e
  | .u => u
  | .club => c

variable (F : Matrix (Params m))

def graph (a : Fin (m+1) → α) (i x d w : α) : Matrix α :=
  (Matrix.ordinal i).and ((Matrix.subset x (a (Fin.last m))).and
    (((empty d).or (unitBit d)).and (F.rename (args a i x d w))))

def theta (a : Fin (m+1) → α) (q : Ask → α) (p : Reply → α) : Matrix α :=
  let k := a (Fin.last m)
  let G := graph F a
  let g := G (q .index) (q .x) (q .d) (q .w)
  let L := (Matrix.subset (p .fresh) (a 0)).and (Matrix.mem (p .fresh) (q .collection)).neg
  let T := (Matrix.ordinal (q .index)).imp (G (q .index) (p .x) (p .d) (p .w))
  let S := (Matrix.subset (q .x) k).imp (G (p .index) (q .x) (p .e) (p .u))
  let U := (g.and (G (q .index) (q .y) (q .e) (q .u))).imp
    ((Matrix.eq (q .x) (q .y)).and (Matrix.eq (q .d) (q .e)))
  let P := (g.and ((unitBit (q .d)).and (club (q .club) k))).imp (meets (q .x) (q .club))
  let N := (g.and (empty (q .d))).imp
    ((club (p .club) k).and (meets (q .x) (p .club)).neg)
  L.and (T.and (S.and (U.and (P.and N))))

def sentence : PiTwo (U m) Reply :=
  let a : Fin (m+1) → U m ⊕ Reply := fun i => .inl (.inl i)
  let l : Fin m → U m ⊕ Reply := fun j => .inl (.inr (.inl j))
  let q : Ask → U m ⊕ Reply := fun t => .inl (.inr (.inr t))
  ⟨(check a l).imp ((escape a (.inr .escape)).or (theta F a q Sum.inr))⟩

variable (R : W → W → Prop)

def Graph (a : Fin (m+1) → W) (i x d w : W) :=
  Checks.Ord R i ∧ Checks.Subset R x (a (Fin.last m)) ∧
    (Empty R d ∨ UnitBit R d) ∧ F.eval R (args a i x d w)

theorem graph_eval (v : α → W) (a : Fin (m+1) → α) (i x d w : α) :
    (graph F a i x d w).eval R v ↔ Graph F R (v ∘ a) (v i) (v x) (v d) (v w) := by
  have eq : v ∘ args a i x d w = args (v ∘ a) (v i) (v x) (v d) (v w) := by
    funext j
    rcases j with j|(_|_|_|_) <;> rfl
  simp only [graph,Graph,Matrix.eval_and,Matrix.eval_ordinal,Matrix.eval_subset,
    Matrix.eval_or,empty_eval,unit_eval,Matrix.eval_rename,eq,Function.comp_apply]

def Conditions (a : Fin (m+1) → W) (q : Ask → W) (p : Reply → W) :=
  let k := a (Fin.last m)
  let g := Graph F R a (q .index) (q .x) (q .d) (q .w)
  (Checks.Subset R (p .fresh) (a 0) ∧ ¬ R (p .fresh) (q .collection)) ∧
  (Checks.Ord R (q .index) → Graph F R a (q .index) (p .x) (p .d) (p .w)) ∧
  (Checks.Subset R (q .x) k → Graph F R a (p .index) (q .x) (p .e) (p .u)) ∧
  (g ∧ Graph F R a (q .index) (q .y) (q .e) (q .u) → q .x = q .y ∧ q .d = q .e) ∧
  (g ∧ UnitBit R (q .d) ∧ Club R (q .club) k → Meets R (q .x) (q .club)) ∧
  (g ∧ Empty R (q .d) → Club R (p .club) k ∧ ¬ Meets R (q .x) (p .club))

theorem theta_eval (v : α → W) (a : Fin (m+1) → α) (q : Ask → α) (p : Reply → α) :
    (theta F a q p).eval R v ↔ Conditions F R (v ∘ a) (v ∘ q) (v ∘ p) := by
  simp only [theta,Conditions,Matrix.eval_and,Matrix.eval_imp,Matrix.eval_ordinal,
    Matrix.eval_subset,Matrix.eval_mem,Matrix.eval_neg,Matrix.eval_eq,graph_eval,
    club_eval,meets_eval,empty_eval,unit_eval,Function.comp_apply]

theorem sentence_eval (a : Fin (m+1) → W) (l : Fin m → W) (q : Ask → W) (p : Reply → W) :
    (sentence F).body.eval R (Sum.elim (Sum.elim a (Sum.elim l q)) p) ↔
      (Lists R a l → Escape R a (p .escape) ∨ Conditions F R a q p) := by
  simp only [sentence,Matrix.eval_imp,Matrix.eval_or,check_eval,escape_eval,theta_eval]
  rfl

end Continuum.FiniteHeight.Template
