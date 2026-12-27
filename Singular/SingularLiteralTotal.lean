import SingularLiteralFit
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Literal
open Continuum Cardinal Value Set SmallName Internal Language
open Language.Matrix (add)
open Continuum.Index (rank rank_lt ofOrd rank_ofOrd rank_inj)
open BooleanTest (lit)
local notation "Ix" => Continuum.Index
local notation "H₁" => Continuum.Index ℵ₁
local notation "Mat" => Language.Matrix
variable {P : Type} [Preorder P] [Nonempty P] {α β : Type} {I : Type*} {g : α → Obj P}
    {p q : P} {a b : Ordinal.{0}} {i j : α}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Diagram Stage Address
variable {ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁} {A : Listed K limit (book ch) P}
  {c : Fin 3 → α}

variable {s k d x y L : α} {w u : Diagram.O}

def pairing (m : Obj P) (x y : Diagram.O) : Value P :=
  bSet.pair (ground P x) (ground P y) ∈ᴮ m

def relate (m : Obj P) (w a x y : Diagram.O) (p : P) :=
  x < w ∧ y < a ∧ (pairing m x y).atCond p

def row (m d x : α) : Existential α :=
  .all d (someIn (some x) (Literal.test (Language.Matrix.link (some (some m)) (some none) none)))

def column (m d x : α) : Existential α :=
  .all x (someIn (some d) (Literal.test (Language.Matrix.link (some (some m)) none (some none))))

def total (m d x : α) := (row m d x).and (column m d x)

variable {m : α}

theorem row_iff (cap : Collects ℵ₁ P) (l : w.card ≤ K) (t : a.card ≤ K)
    (hx : g x = ground P a) (hd : g d = ground P w) :
    (eval g (row m d x)).atCond p ↔ ∀ z : Iio w, ∀ q ≤ p, ∃ u ≤ q,
      ∃ y : Iio a, (pairing (g m) z.val y.val).atCond u := by
  rw [row,forces_all (initial l) cap hd]
  apply forall_congr'
  intro z
  rw [forces_some (initial t) (g := add g (ground P z.val)) (i := some x) hx]
  simp only [test_eq,truth_link]
  rfl

theorem column_iff (cap : Collects ℵ₁ P) (l : w.card ≤ K) (t : a.card ≤ K)
    (hx : g x = ground P a) (hd : g d = ground P w) :
    (eval g (column m d x)).atCond p ↔ ∀ y : Iio a, ∀ q ≤ p, ∃ u ≤ q,
      ∃ z : Iio w, (pairing (g m) z.val y.val).atCond u := by
  rw [column,forces_all (initial t) cap hx]
  apply forall_congr'
  intro y
  rw [forces_some (initial l) (g := add g (ground P y.val)) (i := some d) hd]
  simp only [test_eq,truth_link]
  rfl

theorem total_present (cap : Collects ℵ₁ P) (l : w.card ≤ K) (t : a.card ≤ K)
    (hx : g x = ground P a) (hd : g d = ground P w) :
    (eval g (total m d x)).atCond p ↔ Present w a (relate (g m) w a) p := by
  rw [total,and_eq,inf_at,row_iff cap l t hx hd,column_iff cap l t hx hd]
  constructor
  · rintro ⟨r,c⟩
    refine ⟨fun _ h e => ⟨e.1,e.2.1,Value.down _ h e.2.2⟩,fun _ e => ⟨e.1,e.2.1⟩,?_,?_⟩
    · intro z h q o
      obtain ⟨u,v,y,e⟩ := r ⟨z,h⟩ q o
      exact ⟨u,v,y.val,h,y.property,e⟩
    intro y h q o
    obtain ⟨u,v,z,e⟩ := c ⟨y,h⟩ q o
    exact ⟨u,v,z.val,z.property,h,e⟩
  intro e
  constructor
  · intro z q o
    obtain ⟨u,v,y,d⟩ := e.left _ z.property q o
    exact ⟨u,v,⟨y,d.2.1⟩,d.2.2⟩
  intro y q o
  obtain ⟨u,v,z,d⟩ := e.right _ y.property q o
  exact ⟨u,v,⟨z,d.1⟩,d.2.2⟩

end Singular.Signal.Literal
end
