import Continuum.NamedPaths

/-! # Closure at short levels and binary splitting in a named tree -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

def Short (θ : Cardinal.{0}) (i : Index ρ) :=
  ∃ S : Set (Index ρ), #S < θ ∧ (∀ j ∈ S, j < i) ∧ ∀ j < i, ∃ k ∈ S, j ≤ k

def CompleteAt (p : P) (i : Index ρ) (T : Level P θ ρ) :=
  ∀ q ≤ p, ∀ x, (∀ j < i, Through q j T x) → Through q i T x

/-- An enumerated top represents every lower level by restriction.
At a successor, completeness includes both binary continuations. -/
def Good (p : P) (h : Index ρ) (T : Level P θ ρ) :=
  ∀ i ≤ h, Short θ i → CompleteAt p i T

theorem Good.down (g : Good p h T) (l : q ≤ p) : Good q h T :=
  fun i d t r k => g i d t r (k.trans l)

theorem Good.cut (g : Good p h T) (l : i ≤ h) : Good p i T :=
  fun j d => g j (d.trans l)

theorem Good.change (g : Good p h T) (e : Equal p h T U) : Good p h U := by
  intro i d t q l x m
  exact ((e.cut d q l x)).mp (g i d t q l x
    (fun j a => (e.cut (a.le.trans d) q l x).mpr (m j a)))

theorem Short.next (inf : ℵ₀ ≤ θ) (lt : i < j) (gap : ∀ k < j, k ≤ i) : Short θ j :=
  ⟨{i},by rw [mk_singleton]; exact one_lt_aleph0.trans_le inf,
    by rintro _ rfl; exact lt,fun k l => ⟨i,rfl,gap k l⟩⟩

def child (x : Path P ρ) (i : Index ρ) (b : Bool) : Path P ρ :=
  fun j => if j = i then Value.const P (b = true) else x j

theorem child_before (p : P) (x : Path P ρ) (i : Index ρ) (b : Bool) :
    Agree p i x (child x i b) := by
  intro j t q _
  rw [child,ite_eq_right t.ne]

theorem Good.split (g : Good p h T) (inf : ℵ₀ ≤ θ)
    (lt : i < j) (l : j ≤ h) (gap : ∀ k < j, k ≤ i)
    (m : Through p i T x) (b : Bool) : Through p j T (child x i b) :=
  g j l (Short.next inf lt gap) p le_rfl _ (fun k t =>
    (m.change (child_before p x i b)).cut (gap k t))

theorem child_conflict (x y : Path P ρ) (lt : i < j)
    (g : Agree p j (child x i true) (child y i false)) : False := by
  have e := g i lt p le_rfl
  rw [child,child,ite_eq_left rfl,ite_eq_left rfl] at e
  exact Bool.false_ne_true (e.mp rfl)

end Continuum.Preparation.Batch.Grove
end
