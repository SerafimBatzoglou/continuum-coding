import Continuum.RegionTrees

/-! # Extending a side name defined only on the selected prefix -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName BooleanTest Preparation
open FiniteHeight (Points base)
open FiniteHeight.Tower.Eval (Bits Proper bits proper)
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {p q : P} {a : Value P} {Z W : FiniteHeight.Tower.Eval.Bits 1 P}

variable {R : Type} [Preorder R] {π : Projection R P}

def unrestricted (f : Value (Region π a)) : Value R :=
  Value.close fun r => ∃ c : Region π a, r ≤ c.val ∧ f.atCond c

theorem unrestricted_iff (f : Value (Region π a)) (x : Region π a) :
    (unrestricted f).atCond x.val ↔ f.atCond x := by
  constructor
  · intro h
    apply Value.regular
    intro y l
    obtain ⟨r,b,c,d,m⟩ := h y.val l
    exact ⟨⟨r,a.down (π.mono b) y.property⟩,b,f.down d m⟩
  · exact fun h y l => ⟨y,le_rfl,x,l,h⟩

theorem unrestricted_eq (f : Value (Region π a)) :
    pull (forgetRegion π a) (unrestricted f) = f :=
  Value.ext (unrestricted_iff f)

variable {I : Type} [LinearOrder I] {T : Trees P I}

def stageBase (S : Rules T) (A : Set I) : Projection (Stage S A) P where
  proj p := p.val.base
  mono _ _ h := h.1
  lift x y l := by
    have h := Raw.strengthen l
    exact ⟨⟨_,x.property.1.shrink h Subset.rfl,x.property.2⟩,h,le_rfl⟩

variable {B : Set Mu} {u v : Ordinal.{0}} {b : Value (A.SplitOrder B)}

abbrev LocalInputs (B : Set Mu) (u v : Ordinal.{0}) (b : Value (A.SplitOrder B)) :=
  v.ToType → Bool → TreeOn (pull (toA B u.ToType) b)

def completedPairs (N : LocalInputs B u v b) : Inputs B u v :=
  fun i t => (N i t).input

abbrev selectedPrefix (N : LocalInputs B u v b) (i : v.ToType)
    (S : Rules (Nodes.numbered (number (completedPairs N)))) :=
  Region (stageBase S (Iio i)) (pull (toA B u.ToType) b)

abbrev LocalSides (N : LocalInputs B u v b) :=
  ∀ i : v.ToType, ∀ S : Rules (Nodes.numbered (number (completedPairs N))),
    Value (selectedPrefix N i S)

def completedSides {N : LocalInputs B u v b} (f : LocalSides N) : SideNames (completedPairs N) :=
  fun i S => unrestricted (f i S)

def AgreesHere {N : LocalInputs B u v b} (D : treePlan (completedPairs N))
    (f : LocalSides N) :=
  (∀ i t p, b.atCond ((toA B u.ToType).proj p) →
    EqualBits p (N i t).Z (completedPairs N i t).Z) ∧
    ∀ i, pull (forgetRegion (stageBase (prior D.terms (Iio i)) (Iio i))
      (pull (toA B u.ToType) b)) (D.sideBefore i) = f i (prior D.terms (Iio i))

theorem agrees_here {N : LocalInputs B u v b} {D : treePlan (completedPairs N)}
    {f : LocalSides N} (imp : Implements D (completedSides f)) : AgreesHere D f := by
  refine ⟨fun i t _ h => (N i t).active h,fun i => ?_⟩
  rw [imp.1 i]
  exact unrestricted_eq _

end Continuum.Iteration.Prescribe
end
