module

public import Continuum.CohenReals
public import Continuum.Syntax

/-! # Forcing recursion on names with at most κ immediate entries -/

@[expose] public section
namespace Continuum
open Cardinal Language


/-- A well-founded tree of conditions. There is no rank or coordinate
restriction on siblings other than the cardinal bound. -/
inductive SmallName (κ : Cardinal.{0}) (P : Type) : Type 1 where
  | node (I : Type) (small : #I ≤ κ) (cond : I → P) (child : I → SmallName κ P)

namespace SmallName
variable {κ : Cardinal.{0}} {P R : Type}

def map (f : P → R) : SmallName κ P → SmallName κ R
  | .node I h a x => .node I h (f ∘ a) (fun i => (x i).map f)

variable [Preorder P]

def joint (p a : P) (h : P → Prop) := ∀ q ≤ p, q ≤ a → h q

def dense (p : P) (h : P → Prop) := ∀ q ≤ p, ∃ r ≤ q, h r

/-- The two inclusions of names. Both recursive calls retain the left
subtree on the left, including when testing the reverse inclusion. -/
def same : SmallName κ P → SmallName κ P → P → Prop
  | .node _ _ a x, .node _ _ b y, p =>
    (∀ i, joint p (a i) fun q => dense q fun r =>
      ∃ j, r ≤ b j ∧ same (x i) (y j) r) ∧
    (∀ j, joint p (b j) fun q => dense q fun r =>
      ∃ i, r ≤ a i ∧ same (x i) (y j) r)
termination_by structural x _ _ => x

def member (x : SmallName κ P) : SmallName κ P → P → Prop
  | .node _ _ a y, p => dense p fun r => ∃ j, r ≤ a j ∧ same x (y j) r

def ball (p : P) (z : SmallName κ P) (g : SmallName κ P → P → Prop) :=
  match z with
  | .node _ _ a x => ∀ i, joint p (a i) (g (x i))

def check : {α : Type} → Matrix α → (α → SmallName κ P) → P → Prop
  | _, .mem i j, v, p => member (v i) (v j) p
  | _, .eq i j, v, p => same (v i) (v j) p
  | _, .neg f, v, p => ∀ q ≤ p, ¬ check f v q
  | _, .and f g, v, p => check f v p ∧ check g v p
  | _, .all i f, v, p => ball p (v i) fun z => check f (Matrix.add v z)

variable {U E : Type} [Fintype U] [Fintype E]

/-- Π₂ forcing with all name variables ranging over this hereditary
size class. Identification with forcing over H requires a small-name
theorem in the ground model. -/
def forces (κ : Cardinal.{0}) (p : P) (φ : PiTwo U E) : Prop :=
  ∀ x : U → SmallName κ P, dense p fun q =>
    ∃ y : E → SmallName κ P, check φ.body (Sum.elim x y) q

end SmallName
end Continuum
