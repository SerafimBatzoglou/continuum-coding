module

public import Continuum.HeightClub

/-! # Certifying the order type of an initial image of an enumeration -/

@[expose] public section
namespace Continuum.FiniteHeight
open Cardinal Ordinal Language Set
variable {height : ℕ}

namespace Columns
open Table
variable {ρ : Cardinal.{0}} {b : Address ρ}

noncomputable def imageEquiv (e : Enum b) (i : Continuum.Index ρ) :
    ↥(Iio i) ≃ ↥(initial e i) := by
  let f : ↥(Iio i) → ↥(initial e i) := fun x => ⟨(e x.val).val,x.val,x.property,rfl⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    apply Subtype.ext
    apply e.injective
    exact Subtype.ext (congrArg (fun z : ↥(initial e i) => z.val) h)
  · rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩

theorem column_iff (e : Enum b) (i j : Continuum.Index ρ) :
    column e i = j ↔ ∃ g : ↥(Iio i) ≃ ↥(Iio j),
      ∀ x y, (e x.val).val < (e y.val).val ↔ g x < g y := by
  have eq : column e i = j ↔ typeLT (initial e i) = typeLT (Iio j) := by
    rw [← Continuum.Index.rank_inj.eq_iff, column_rank]
    rfl
  rw [eq]
  change type (LT.lt : ↥(initial e i) → _ → Prop) = type (LT.lt : ↥(Iio j) → _ → Prop) ↔ _
  rw [type_eq]
  let F := imageEquiv e i
  constructor
  · rintro ⟨u⟩
    refine ⟨F.trans u.toEquiv,fun x y => ?_⟩
    exact (u.map_rel_iff (a := F x) (b := F y)).symm
  · rintro ⟨g,h⟩
    refine ⟨⟨F.symm.trans g,?_⟩⟩
    intro x y
    obtain ⟨u,rfl⟩ := F.surjective x
    obtain ⟨v,rfl⟩ := F.surjective y
    change g (F.symm (F u)) < g (F.symm (F v)) ↔ _
    rw [F.symm_apply_apply,F.symm_apply_apply]
    exact (h u v).symm

variable (h : ρ ≤ base height)

/-- The graph for the enumeration uses only ordinals below b. -/
noncomputable def target (b : Address ρ) : Segment height ↥(Iio b.val) :=
  Segment.initial b.val ((Order.lt_succ_iff.mp (lt_ord.mp (Continuum.Index.rank_lt b.val))).trans h)

noncomputable def below (i : Continuum.Index ρ) : Segment height ↥(Iio i) :=
  Segment.initial i ((lt_ord.mp (Continuum.Index.rank_lt i)).le.trans h)

def Enumerates (f : V height) (e : Enum b) := (Segment.whole h).Graph (target h b) f e

theorem correct {f : V height} {e : Enum b} (hf : Enumerates h f e) (i j : Continuum.Index ρ) :
    (∃ g, Checks.Column f (target h b).bound ((Codec.ordinal h).val i)
      ((Codec.ordinal h).val j) g) ↔ column e i = j := by
  rw [column_iff]
  let A := below h i
  let B := below h j
  have first (x y : ↥(Iio i)) :
      Checks.ImageLt f (target h b).bound (A.val x) (A.val y) ↔
        (e x.val).val < (e y.val).val := by
    have he := Segment.Graph.imageLt hf x.val y.val
    exact he.trans (Segment.initial_lt _ _ _ _)
  have second (g : V height) (k : ↥(Iio i) ≃ ↥(Iio j)) (hg : A.Graph B g k)
      (x y : ↥(Iio i)) :
      Checks.ImageLt g B.bound (A.val x) (A.val y) ↔ k x < k y :=
    (hg.imageLt x y).trans (Segment.initial_lt _ _ _ _)
  constructor
  · rintro ⟨g,bj,iso⟩
    obtain ⟨k,hg⟩ := (A.bij_iff B g).mp bj
    refine ⟨k,fun x y => (first x y).symm.trans ?_⟩
    exact (iso _ (A.inside x) _ (A.inside y)).trans (second g k hg x y)
  · rintro ⟨k,hk⟩
    obtain ⟨g,hg⟩ := A.graph_exists B k
    refine ⟨g,(A.bij_iff B _).mpr ⟨k,hg⟩,?_⟩
    intro x hx y hy
    obtain ⟨u,rfl⟩ := (A.member _).mp hx
    obtain ⟨v,rfl⟩ := (A.member _).mp hy
    exact (first u v).trans ((hk u v).trans (second g k hg u v).symm)

end Columns
end Continuum.FiniteHeight
