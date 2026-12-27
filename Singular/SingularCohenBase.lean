import SingularLimits
import ContinuumChoice.Positive
import Continuum.CompositePositive
import Continuum.Projection
/-! For every complete subalgebra of the smaller Cohen completion, use its
actual nonzero order. The original visible forcing projects densely to it. -/
noncomputable section
namespace Singular.Factors
open Continuum Cardinal SingularProduct Set ContinuumChoice
open Iteration.Prescribe (compose)
open BooleanTest (pull pull_join)
variable {T : Trees} {I P R : Type} [Preorder P] [Preorder R]

def DenseImage (π : Projection P R) := ∀ r, ∃ p, π.proj p ≤ r

theorem denseRegular {π : Projection P R} (d : DenseImage π) (h : AllReg P) : AllReg R := by
  intro κ reg α l q f total single co
  obtain ⟨p,k⟩ := d q
  let g i j := pull π (f i j)
  apply h κ reg α l p g
  · intro i
    rw [show (⨆ j, g i j) = pull π (⨆ j, f i j) from (pull_join _ _).symm]
    exact Value.down (⨆ j, f i j) k (total i)
  · exact fun x b i a c => single _ ((π.mono b).trans k) i a c
  · intro j
    have t : (pull π (⨆ i, ⨆ u : Ici j, f i u.val)).atCond p := Value.down (⨆ i, ⨆ u : Ici j, f i u.val) k (co j)
    simp only [pull_join] at t
    exact t

theorem baseModel {π : Projection P R} [Nonempty P] (d : DenseImage π)
    (h : AllReg P) : Model R := by
  let _ : Nonempty R := Nonempty.map π.proj inferInstance
  have r := denseRegular d h
  exact ⟨inferInstance,bot_lt_top,SmallName.models _,keepsCard r,keepsCof r⟩

abbrev Coordinates (I : Type) := I × ℕ
abbrev Add (I : Type) := Cohen.AddReals I

theorem number (small : #I ≤ K) : Nonempty (Coordinates I ↪ SingularProduct.Bits) := by
  apply (Cardinal.le_def _ _).mp
  simp only [Coordinates,mk_prod,lift_id,mk_nat,
    show #SingularProduct.Bits = K from mk_ord_toType _]
  exact (mul_le_mul' small (aleph0_le_aleph _)).trans_eq (mul_eq_self (aleph0_le_aleph _))

def restrictBits (T : Trees) (e : Coordinates I ↪ SingularProduct.Bits) :
    Projection (Visible T) (Add I) where
  proj p := Cohen.pull e p.out.2
  mono := by
    intro p q l i m
    change p.out.2.val (e i) = q.out.2.val (e i)
    change q.out.2.val (e i) ≠ none at m
    cases t : q.out.2.val (e i) with
    | none => exact (m t).elim
    | some b => exact visibleBit _ b l t
  lift p q l := by
    obtain ⟨r,k,t⟩ := Cohen.exact_lift e p.out.2 q l
    exact ⟨⟨(p.out.1,r)⟩,(showPart T).mono (show (p.out.1,r) ≤ p.out from ⟨le_rfl,k⟩),t.le⟩

theorem ontoBits [Nonempty (Visible T)] (e : Coordinates I ↪ SingularProduct.Bits) :
    Function.Surjective (restrictBits T e).proj := by
  intro q
  let p := Classical.choice (inferInstance : Nonempty (Visible T))
  exact ⟨⟨(p.out.1,Cohen.push e q)⟩,Cohen.ext (funext (Cohen.push_val e q))⟩

variable {D : Set (Value (Add I))}
def toBase (T : Trees) (e : Coordinates I ↪ SingularProduct.Bits) (c : Closed D) :
    Projection (Visible T) (Positive D) :=
  compose (restrictBits T e) (ContinuumChoice.project c)

theorem denseBase [Nonempty (Visible T)] (e : Coordinates I ↪ SingularProduct.Bits)
    (c : Closed D) : DenseImage (toBase T e c) := by
  intro q
  obtain ⟨s,l⟩ := somewhere q.property.2
  obtain ⟨p,t⟩ := ontoBits (T := T) e s
  refine ⟨p,?_⟩
  change (ContinuumChoice.project c).proj ((restrictBits T e).proj p) ≤ q
  rw [t]
  exact cover_le q.property.1 (Value.le_cone.mpr l)

theorem exactImage (T : Trees) (e : Coordinates I ↪ SingularProduct.Bits) (c : Closed D) :
    range (pull (toBase T e c)) = pull (restrictBits T e) '' D := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨inflate x,inflate_mem c x,?_⟩
    rw [← project_inflate c x]
    rfl
  · rintro ⟨x,m,rfl⟩
    refine ⟨ContinuumChoice.read D x,?_⟩
    exact congrArg (pull (restrictBits T e)) (project_read c m)

end Singular.Factors
end
