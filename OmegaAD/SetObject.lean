import OmegaAD.Direct
import Moore.CommonPower

/-! An actual name for the family in the Boolean universe and an
identification on arbitrary names, including names that are subsets
of the height only on a proper Boolean region. -/
noncomputable section
open scoped Flypitch bSet
namespace OmegaAD.Model
open Continuum SmallName Value Logic Forcing
variable {P : Type} [Preorder P] [Nonempty P] {p : P} {on : Bool}
  {x y : Obj P} {A B : Forcing.Name P}

abbrev K (P : Type) [Preorder P] [Nonempty P] := ground P height
abbrev write (A : Forcing.Name P) := (Boolean.pts P).write A
abbrev trace (x : Obj P) := (Boolean.pts P).trace x

def familySet (P : Type) [Preorder P] [Nonempty P] (on : Bool) : Obj P :=
  bSet.mk (Forcing.Name P) write (members on)

theorem congruent (h : (x =ᴮ y).atCond p)
    (u : ((formula on).truth (K P) x).atCond p) : ((formula on).truth (K P) y).atCond p := by
  apply (all_at ..).mpr
  intro z
  refine truth_subst _ ((all_at ..).mp u z) ?_
  intro i
  cases i with
  | height => exact eq_refl _ _
  | set => exact h
  | u _ => exact eq_refl _ _

theorem unpack (h : (x ⊆ᴮ K P).atCond p) : (x =ᴮ write (trace x)).atCond p := by
  unfold K at h
  rw [slots] at h
  exact (Boolean.pts P).reconstruct _ h (fun _ _ _ => Iff.rfl)

theorem subset (h : ((formula on).truth (K P) x).atCond p) : (x ⊆ᴮ K P).atCond p := by
  rw [K,boolean_any] at h
  exact h.1

theorem member (x : Obj P) (on : Bool) :
    (x ∈ᴮ familySet P on) = (formula on).truth (K P) x := by
  apply Value.ext
  intro p
  constructor
  · intro h
    apply Value.regular
    intro q l
    obtain ⟨r,k,A,u,m⟩ := (raw_member ..).mp h q l
    exact ⟨r,k,congruent (eq_flip m) u⟩
  · intro h
    have m := unpack (subset h)
    apply (raw_member ..).mpr
    intro q k
    exact ⟨q,le_rfl,trace x,Value.down _ k (congruent m h),Value.down _ k m⟩

theorem written (on : Bool) (A : Forcing.Name P) :
    (write A ∈ᴮ familySet P on) = members on A := member _ _

theorem point (A : Forcing.Name P) (i : I) :
    ((Boolean.pts P).point i ∈ᴮ write A) = A i :=
  congrFun ((Boolean.pts P).trace_write A) i

theorem eq_write : (write A =ᴮ write B).atCond p ↔ (Equal A B).atCond p := by
  rw [eq_at]
  constructor
  · intro t q k i
    rw [← point A,← point B]
    exact ⟨mem_subst (eq_refl _ _) (Value.down _ k t),
      mem_subst (eq_refl _ _) (Value.down _ k (eq_flip t))⟩
  · intro g
    apply (Boolean.pts P).reconstruct B
    · rw [(Boolean.pts P).contained]
      trivial
    · intro i q k
      rw [point]
      exact (g q k i).symm

end OmegaAD.Model
