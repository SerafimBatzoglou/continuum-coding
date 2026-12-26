import Continuum.RegularClosure
import Continuum.SimultaneousBounds
import Continuum.ClosureClub

/-! # Club containment for a quotient satisfying the chain condition

The intermediate order reads the possible least points of the club above
each ordinal. Their values are locally bounded by the quotient chain
condition. The simultaneous closure points of these bounds form the
desired club. This argument works below the given condition itself.
-/
noncomputable section
namespace Continuum.StationaryName.ClubProof
open Cardinal Set Value Preparation Preparation.Batch

variable {κ : Cardinal.{0}} {P R : Type} [Preorder P] [Preorder R]

/-- A decision of the first point strictly above u. -/
def First (c : Name κ R) (u v : Index κ) (x : R) :=
  u < v ∧ (c v).atCond x ∧ ∀ w, u < w → w < v → ∀ y ≤ x, ¬ (c w).atCond y

theorem decide_first (reg : RegularHeight κ) {c : Name κ R} {r : R} (h : ClubAt c r)
    (u : Index κ) (x : R) (l : x ≤ r) : ∃ y ≤ x, ∃ v, First c u v y := by
  let _ := reg.no_max
  obtain ⟨w,uw⟩ := exists_gt u
  obtain ⟨y,yx,v,m⟩ := (some_at ..).mp (h.1 w) x l
  let S := {j | u < j ∧ ∃ t ≤ x, (c j).atCond t}
  have ne : S.Nonempty := ⟨v.val,uw.trans_le v.property,y,yx,m⟩
  obtain ⟨j,⟨a,z,b,d⟩,min⟩ := wellFounded_lt.has_min S ne
  exact ⟨z,b,j,a,d,fun k e f t g n => min k ⟨e,t,g.trans b,n⟩ f⟩

theorem first_unique {c : Name κ R} {u v w : Index κ} {x y : R}
    (a : First c u v x) (b : First c u w y) (h : Compatible x y) : v = w := by
  obtain ⟨z,zx,zy⟩ := h
  exact le_antisymm
    (not_lt.mp fun l => a.2.2 _ b.1 l z zx (Value.down _ zy b.2.1))
    (not_lt.mp fun l => b.2.2 _ a.1 l z zy (Value.down _ zx a.2.1))

/-- The set of possible answers at u can have several elements in the
intermediate model. A local upper bound suffices for the club calculation. -/
theorem bounded_club {I : Type} (cp : ClosurePoints κ P) (small : #I < κ)
    {D : I → Index κ → Index κ → P → Prop}
    (down : ∀ i u v p q, q ≤ p → D i u v p → D i u v q)
    (bound : ∀ i u x, ∃ y ≤ x, ∃ b, ∀ z ≤ y, ∀ a, D i u a z → a < b)
    (p : P) (o : Index κ) : ClubAt (closureClub D o) p := by
  constructor
  · intro a
    apply (some_at ..).mpr
    intro q _
    obtain ⟨r,l,b,h,m⟩ := bound_triangle cp small D down bound q (max a o)
    refine ⟨r,l,⟨b,(le_max_left _ _).trans h.le⟩,(closureClub_at down).mpr
      ⟨(le_max_right _ _).trans_lt h,?_⟩⟩
    exact fun i u d v t k => m t k i u d v
  · intro q _ a ne app
    apply (closureClub_at down).mpr
    obtain ⟨_,_,j,w⟩ := (some_at ..).mp ne q le_rfl
    refine ⟨((closureClub_at down).mp w).1.trans j.property,?_⟩
    intro i u l v t k m
    obtain ⟨r,d,b,g⟩ := (some_at ..).mp (app u l) t k
    exact (((closureClub_at down).mp g).2 i u b.property.1 v r le_rfl
      (down i u v _ _ d m)).trans b.property.2

theorem result : Jech113aOver := by
  intro κ reg P R _ _ _ _ π _ preserved cc c r h
  obtain ⟨o⟩ := Index.nonempty reg.unct.le
  let D (_ : Unit) (u v : Index κ) (p : P) := ∃ x, p ≤ π.proj x ∧ First c u v x
  have down : ∀ i u v p q, q ≤ p → D i u v p → D i u v q := by
    rintro i u v p q l ⟨x,px,a⟩
    exact ⟨x,l.trans px,a⟩
  have bound (i : Unit) (u : Index κ) (p : P) :
      ∃ y ≤ p, ∃ b, ∀ z ≤ y, ∀ v, D i u v z → v < b := by
    let G (v : Index κ) (x : R) := cone (π.proj x) ⊓ Value.const P (First c u v x)
    obtain ⟨q,l,b,limit⟩ := cc p G (fun _ _ _ _ m => m.1) (by
      intro z _ a d ne x y m n t tx ty _
      exact ne (first_unique m.2 n.2 ⟨t,tx,ty⟩))
    refine ⟨q,l,b,?_⟩
    rintro z d v ⟨x,k,m⟩
    exact limit z d v x ⟨fun _ t => ⟨_,le_rfl,t.trans k⟩,m⟩
  have small : #Unit < κ := (mk_fintype _).trans_lt (natCast_lt_aleph0.trans reg.unct)
  refine ⟨r,le_rfl,closureClub D o,bounded_club (RegularIn.closure reg preserved)
    small down bound _ _,?_⟩
  intro i t l d
  obtain ⟨oi,cut⟩ := (closureClub_at down).mp d
  have app (u : Index κ) (ui : u < i) : (⨆ v : Ioo u i, c v.val).atCond t := by
    apply (some_at ..).mpr
    intro x k
    obtain ⟨y,yx,v,g⟩ := decide_first reg h u x (k.trans l)
    have vi := cut () u ui v _ (π.mono (yx.trans k)) ⟨y,le_rfl,g⟩
    exact ⟨y,yx,⟨v,g.1,vi⟩,g.2.1⟩
  refine h.2 t l i ((some_at ..).mpr ?_) app
  intro x k
  obtain ⟨y,yx,v,g⟩ := (some_at ..).mp (app o oi) x k
  exact ⟨y,yx,⟨v.val,v.property.2⟩,g⟩

end Continuum.StationaryName.ClubProof
end
