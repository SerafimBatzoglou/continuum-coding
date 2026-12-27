import SingularLocalGround
/-! The obstruction from old subsets at any cardinal. Even a local Boolean
upper comparison forces the loss of the old cardinal when the bound is too low. -/
noncomputable section
open scoped Flypitch bSet
namespace Singular.Obstructions
open Continuum SmallName Internal Value Cardinal Godel BoolSet Preparation SingularProduct
open Ordinal
variable {P : Type} [Preorder P] [Nonempty P] {p : P} {μ κ ν : Cardinal.{0}}

theorem noCover (pr : Preserved P μ) (gap : κ < μ) {z : Obj P}
    (s : Continuum.Index μ → Obj P)
    (sub : ∀ i q, (s i ∈ᴮ z).atCond q)
    (apart : ∀ i j q, (s i =ᴮ s j).atCond q → i = j)
    (h : (Internal.compare z (ground P κ.ord)).atCond p) : False := by
  obtain ⟨q,_,f,t⟩ := (some_at ..).mp h p le_rfl
  have cv := (cover_iff _ _ _ _).mp t
  let g (i : Continuum.Index κ) (j : Continuum.Index μ) := bSet.pair (s j) (slot P i) ∈ᴮ f
  refine no_partial (p := q) pr gap g ?_ ?_
  · intro r k i j l u v
    exact apart j l r (cv.2 _ _ i r k (sub j r) (sub l r) u v)
  exact fun j => (some_at ..).mpr (cv.1 _ q le_rfl (sub j q))

theorem persistence (pr : Preserved P (2 ^ ν))
    (h : (Internal.compare (bSet.bv_powerset (ground P ν.ord))
      (ground P κ.ord)).atCond p) : 2 ^ ν ≤ κ := by
  by_contra! gap
  let D := ν.ord.toZFSet
  have l : #(Continuum.Index (2 ^ ν)) ≤ #(Height.Idx D.powerset) := by
    change #((2 ^ ν : Cardinal.{0}).ord.ToType) ≤ D.powerset.card
    rw [mk_ord_toType,ZFSet.card_powerset,show D.card = ν from
      (card_toZFSet _).trans (card_ord _)]
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp l
  let s := fun i => (Height.enum D.powerset (e i)).val
  refine noCover pr gap (fun i => name P (s i)) ?_ (fun i j _ eq =>
    e.injective ((Height.enum _).injective (Subtype.ext (BoolSet.inj eq)))) h
  intro i p
  have sub : s i ⊆ D := ZFSet.mem_powerset.mp (Height.enum _ _).property
  rw [← le_cone,bSet.mem_powerset_iff,le_cone,bSet.subset_unfold',all_at]
  intro y
  apply (imp_at ..).mpr
  intro q _ m
  apply Value.regular
  intro r k
  obtain ⟨u,b,z,g,f⟩ := (name_mem ..).mp m r k
  exact ⟨u,b,mem_subst (eq_flip f) (nameOrd ν.ord _) (inside (sub g) _)⟩

open SingularHeight
theorem necessary {φ : Language.PiTwo Ask Reply} (h : CanForce φ)
    (lo : ℵ₀ ≤ ν) (hi : ν ≤ K) : 2 ^ ν ≤ ℵ_ (ω+1) := by
  obtain ⟨P,ord,⟨ne,_,_,_,pr,_,_,pow,_⟩,_⟩ := h
  let _ := ne
  let p := Classical.choice ne
  exact persistence (p := p) (pr.1 _) (by rw [(pow ν lo hi).1]; trivial)

theorem impossible {φ : Language.PiTwo Ask Reply}
    (h : (ℵ_ (ω+1) : Cardinal.{0}) < 2 ^ ℵ₀ ∨ ℵ_ (ω+1) < 2 ^ K) : ¬ CanForce φ := by
  intro f
  exact h.elim (fun g => g.not_ge (necessary f le_rfl (aleph0_le_aleph _)))
    (fun g => g.not_ge (necessary f (aleph0_le_aleph _) le_rfl))

end Singular.Obstructions
end
