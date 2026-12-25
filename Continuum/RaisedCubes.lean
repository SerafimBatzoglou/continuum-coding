import Continuum.RaisedComparisons

/-! # Bounds and products for initial boxes of the adjusted tuple order -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)
open Preparation
open Preparation.Batch (width infinite height_le)
open Values (pointAt at_rank Reads reads_lex)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}

variable {R S : BRel m} {r : Binary P} {I J : Type}
open SmallName.Compiled (const_and const_neg)

open Packing
open SmallName.Compiled (slot_mem points_eq agree_at)
variable {ρ η : Cardinal.{0}} {X Y : Type} {h : ρ ≤ base (m+1)} {A : Block ρ X}
    {t : Tuple.Scheme h A} {E : Block η Y}


def part (a : Coordinates P Y) (s : Y → Prop) : Coordinates P {y // s y} :=
  ⟨fun y => a.point y.val,fun h => Subtype.ext (a.apart h)⟩

def cube (E : Block η Y) (a : Coordinates P Y) (i : Continuum.Index η) :=
  family (part a (fun y => E.peak y ≤ i)).point

theorem size_rank (d : η ≤ Order.succ (width m)) (i : Continuum.Index η) :
    (Continuum.Index.rank i).card ≤ width m :=
  Order.lt_succ_iff.mp ((Cardinal.lt_ord.mp (Continuum.Index.rank_lt i)).trans_le d)

theorem small_index (d : η ≤ Order.succ (width m)) (i : Continuum.Index η) :
    Packed (width m) (pointAt P i) := by
  rw [at_rank]
  exact Packed.ground_packed (infinite m) _ (size_rank d i)

theorem small_cube (d : η ≤ Order.succ (width m)) (E : Block η Y) (a : Coordinates P Y)
    (s : ∀ y, Packed (width m) (a.point y)) (i : Continuum.Index η) :
    Packed (width m) (cube E a i) :=
  Packed.of_family (infinite m) _ (Order.lt_succ_iff.mp ((E.small i).trans_le d))
    (fun y => s y.val)

theorem cube_mem (a : Coordinates P Y) (i : Continuum.Index η) (y : Y) (p : P) :
    (a.point y ∈ᴮ cube E a i).atCond p ↔ E.peak y ≤ i := by
  constructor
  · intro h
    obtain ⟨r,l,u,e⟩ := (family_mem ..).mp h p le_rfl
    have eq : y = u.val := a.apart e
    exact eq.symm ▸ u.property
  · intro h
    exact family_entry (part a (fun y => E.peak y ≤ i)).point ⟨y,h⟩ p

theorem cube_atom (inf : ℵ₀ ≤ η) (i : Continuum.Index η) (p : P) :
    (ground P (Order.succ (Continuum.Index.rank i)) =ᴮ
      cube (coord inf) (Coordinates.ord P η.ord) i).atCond p := by
  apply (Internal.eq_iff ..).mpr
  intro x q _
  rw [mem_ground,cube,family_mem]
  constructor
  · intro h u k
    obtain ⟨w,g,b,lt,e⟩ := h u k
    have le := Order.lt_succ_iff.mp lt
    let j := Continuum.Index.ofOrd b (le.trans_lt (Continuum.Index.rank_lt i))
    have eq : Continuum.Index.rank j = b := Continuum.Index.rank_ofOrd _
    have ji : j ≤ i := le_of_not_gt fun gt =>
      le.not_gt ((Continuum.Index.rank_lt_rank.mpr gt).trans_eq eq)
    refine ⟨w,g,⟨j,ji⟩,?_⟩
    change (x =ᴮ pointAt P j).atCond w
    rwa [at_rank,eq]
  · intro h u k
    obtain ⟨w,g,j,e⟩ := h u k
    have ji : j.val ≤ i := j.property
    change (x =ᴮ pointAt P j.val).atCond w at e
    rw [at_rank] at e
    exact ⟨w,g,_,Order.lt_succ_iff.mpr
      (le_of_not_gt fun gt => ji.not_gt (Continuum.Index.rank_lt_rank.mp gt)),e⟩

theorem cube_pair (E : Block η Y) (a : Coordinates P Y) (i : Continuum.Index η) (p : P) :
    (rectangle (cube (coord E.inf) (Coordinates.ord P η.ord) i) (cube E a i)
      (cube ((coord E.inf).pair E) ((Coordinates.ord P η.ord).prod a) i)).atCond p := by
  let U := Coordinates.ord P η.ord
  let D := (coord E.inf).pair E
  simp only [rectangle,inf_at,all_at,imp,imp_at]
  constructor
  · intro z q l hz
    apply Value.regular
    intro u k
    obtain ⟨w,g,⟨⟨x,y⟩,le⟩,e⟩ := (family_mem ..).mp hz u k
    have b : max x (E.peak y) ≤ i := le
    exact ⟨w,g,pick_at (U.point x) ⟨(cube_mem U i x w).mpr (max_le_iff.mp b).1,
      pick_at (a.point y) ⟨(cube_mem a i y w).mpr (max_le_iff.mp b).2,e⟩⟩⟩
  · intro x q l hx y r j hy
    apply Value.regular
    intro u k
    obtain ⟨w,g,z,e⟩ := (family_mem ..).mp hx u (k.trans j)
    obtain ⟨s,t,b,f⟩ := (family_mem ..).mp hy w (g.trans k)
    have h : D.peak (z.val,b.val) ≤ i := max_le z.property b.property
    exact ⟨s,t.trans g,mem_subst (eq_flip (pair_of_eq (Value.down _ t e) f)) (eq_refl _ _)
      ((cube_mem (U.prod a) i (z.val,b.val) s).mpr h)⟩

end Continuum.FiniteHeight.Raised
end
