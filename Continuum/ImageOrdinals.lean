import Continuum.SortedImages
import Continuum.OrdinalParameters

/-! # Existence and the height bound for an order type of an initial image -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {i j n : ℕ}

open Iteration.Final (Same reads reads_iff)
open BooleanTest (lit)
variable {J : Type} {p q : P}

open BooleanTest StationaryName
variable {R : Type} [Preorder R] {π : Projection R P} {r : R}

open Set
variable {a : I} {b : J}


open FiniteHeight.Values (Jech615 RealizesRelation FoundedAt ExtensionalAt downSequence)
variable {E : Index κ → I → Value P} {u v w : Index κ}

variable [Nonempty P] [LinearOrder I] {g : Iio u → Obj P} {α β : Ordinal.{0}}


theorem image_ordinal (bij : ∀ p, BijAt p E) (h : RealizesRelation p (induced E u) g) :
    OrdAt (family g) p := by
  refine ⟨h.tr,?_⟩
  intro x q l mx y z r d my mz
  have ry := h.tr _ _ r (d.trans l) (Value.down _ d mx) my
  have rz := h.tr _ _ r (d.trans l) ry mz
  apply Value.regular
  intro s k
  obtain ⟨t,a,i,e⟩ := (family_mem ..).mp mx s (k.trans d)
  obtain ⟨o,b,j,f⟩ := (family_mem ..).mp ry t (a.trans k)
  obtain ⟨w,c,v,n⟩ := (family_mem ..).mp rz o (b.trans (a.trans k))
  have wr := c.trans (b.trans (a.trans k))
  have wp := wr.trans (d.trans l)
  have ei := Value.down _ (c.trans b) e
  have fj := Value.down _ c f
  have ij := (h.rel j i w wp).mpr (mem_subst fj ei (Value.down _ wr my))
  have jv := (h.rel v j w wp).mpr (mem_subst n fj (Value.down _ wr mz))
  exact ⟨w,c.trans (b.trans a),mem_subst (eq_flip n) (eq_flip ei)
    ((h.rel v i w wp).mp (induced_trans bij jv ij))⟩

theorem image_bound (pr : Preserved P κ) (h : (family g =ᴮ ground P α).atCond p) :
    α < κ.ord := by
  by_contra! bad
  obtain ⟨e⟩ : Nonempty (Index #(Iio u) ≃ Iio u) := Cardinal.eq.mp (mk_ord_toType _)
  let F (j : Index #(Iio u)) (i : Index κ) := g (e j) =ᴮ slot P i
  refine no_partial (p := p) pr (Index.small u) F ?_ ?_
  · intro q _ j x y a b
    exact slot_eq (eq_trans (eq_flip a) b)
  · intro i
    have m : (slot P i ∈ᴮ family g).atCond p :=
      mem_subst (eq_refl _ _) (eq_flip h) (mem_lt (i.toOrd.property.trans_le bad) p)
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,d,j,b⟩ := (family_mem ..).mp m q l
    obtain ⟨a,rfl⟩ := e.surjective j
    exact ⟨r,d,a,eq_flip b⟩

def HasType (E : Index κ → I → Value P) (u : Index κ) (α : Ordinal.{0}) (p : P) :=
  ∃ g : Iio u → Obj P, RealizesRelation p (induced E u) g ∧ (family g =ᴮ ground P α).atCond p

theorem HasType.down (h : HasType E u α p) (l : q ≤ p) : HasType E u α q := by
  obtain ⟨g,t,m⟩ := h
  exact ⟨g,t.mono l,Value.down _ l m⟩

theorem type_exists [WellFoundedLT I] (mc : Jech615) (pr : Preserved P κ)
    (bij : ∀ p, BijAt p E) (u : Index κ) (p : P) :
    ∃ q ≤ p, ∃ a : Index κ, HasType E u (Index.rank a) q := by
  obtain ⟨q,l,g,h⟩ := mc.existence p _ (induced_founded bij u p)
    (induced_ext bij u p) p le_rfl
  obtain ⟨r,d,α,e⟩ := Iteration.Prescribe.decide_ordinal _ q (image_ordinal bij h)
  refine ⟨r,d.trans l,Index.ofOrd α (image_bound pr e),g,h.mono d,?_⟩
  rwa [Index.rank_ofOrd]

end Continuum.Preparation.Batch
end
