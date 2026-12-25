import Continuum.SplitPrepared

/-! # Many distinct canonical nodes on a level of a named splitting tree -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


variable {B : Levels P θ ρ} {C : Node θ ρ ↪ Index ρ}

theorem Good.differ (g : Good p h (B h)) (inf : ℵ₀ ≤ θ) (a : Index θ) (t : i < h) :
    ∃ q ≤ p, ∃ b, (node B (h,b)).atCond q ∧ Off B (B h a) i (h,b) q := by
  obtain ⟨j,d,min⟩ := wellFounded_lt.has_min (Ioi i) ⟨h,t⟩
  have lt : i < j := d
  have gap : ∀ k < j, k ≤ i := fun _ u => le_of_not_gt fun v => min _ v u
  have le : j ≤ h := le_of_not_gt (min _ t)
  let x := B h a
  have through := (Through.entry p h (B h) a).cut t.le
  have alt (b : Bool) (r : P) (l : r ≤ p) :
      ∃ q ≤ r, ∃ v, (node B (h,v)).atCond q ∧ Agree q j (child x i b) (B h v) := by
    obtain ⟨z,e,k,m⟩ := (g.split inf lt le gap through b) r l
    obtain ⟨q,w,v,n,y⟩ := Through.label (B := B) (Through.entry z h (B h) k)
    exact ⟨q,w.trans e,v,n,(m.down w).trans (y.cut le)⟩
  obtain ⟨s,l,m|m⟩ := (x i).casesAt p
  · obtain ⟨r,u,b,n,e⟩ := alt false s l
    refine ⟨r,u.trans l,b,n,t,(child_before _ _ _ false).trans (e.cut lt.le),?_⟩
    intro z y w
    have f := (e i lt z y).mpr ((w z le_rfl).mp (Value.down _ (y.trans u) m))
    rw [child,ite_eq_left rfl] at f
    exact Bool.false_ne_true f
  obtain ⟨r,u,b,n,e⟩ := alt true s l
  refine ⟨r,u.trans l,b,n,t,(child_before _ _ _ true).trans (e.cut lt.le),?_⟩
  intro z y w
  apply m z (y.trans u)
  apply (w z le_rfl).mpr
  apply (e i lt z y).mp
  rw [child,ite_eq_left rfl]
  exact rfl

def present (B : Levels P θ ρ) (h : Index ρ) (p : P) :=
  {b : Index θ | (node B (h,b)).atCond p}

theorem Tree.many (g : Tree B) (inf : ℵ₀ ≤ θ) (l : #(Iio h) < height 1)
    (d : NoLists P) (p : P) : ∃ q ≤ p, #(Iio h) ≤ #(present B h q) := by
  obtain ⟨a⟩ := Index.nonempty inf
  let F (i : Iio h) (b : Index θ) := node B (h,b) ⊓ Value.close (Off B (B h a) i.val (h,b))
  obtain ⟨q,k,m⟩ := d l F p (by
    intro i
    apply (some_at ..).mpr
    intro r _
    obtain ⟨s,e,b,u,n⟩ := (g.good r h).differ inf a i.property
    exact ⟨s,e,b,u,fun _ z => ⟨_,le_rfl,n.down z⟩⟩)
  choose f v using m
  let w (i : Iio h) : present B h q := ⟨f i,(v i).1⟩
  have sep (i j : Iio h) (t : i < j) (eq : w i = w j) : False := by
    have e : f i = f j := congrArg Subtype.val eq
    obtain ⟨r,y,u⟩ := (v i).2 q le_rfl
    obtain ⟨z,x,b⟩ := (v j).2 r y
    rw [e] at u
    exact (u.down x).apart b t (Agree.refl _ _ _)
  refine ⟨q,k,mk_le_of_injective (f := w) ?_⟩
  intro i j e
  exact le_antisymm (le_of_not_gt fun t => sep j i t e.symm) (le_of_not_gt fun t => sep i j t e)

end Continuum.Preparation.Batch.Grove
end
