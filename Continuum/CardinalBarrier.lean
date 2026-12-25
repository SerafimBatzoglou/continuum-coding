import Continuum.OrdinalPreserved
import Continuum.ClosedTransfer

/-! # Uniform bounds for the finite list of initial ordinals -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName.Internal
open Cardinal Value Preparation bSet Fol

variable {P : Type} [Preorder P] [Nonempty P] {p : P} {κ : Cardinal.{0}} {m : ℕ}

/-- The list interpretation needs the successor computation and the
impossibility of covering the whole successor by its predecessor. -/
structure FiniteLevels (P : Type) [Preorder P] [Nonempty P] : Prop where
  successor : ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → ∀ x : Obj P,
    ordinalValue x ⊓ small x (ground P κ.ord) = x ∈ᴮ ground P (Order.succ κ).ord
  barrier : ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → ∀ f : Obj P, ∀ p : P,
    ¬ CoveredAt κ (ground P (Order.succ κ).ord) f p

theorem finite_ccc (ccc : CCC P) : FiniteLevels P := by
  refine ⟨fun _ inf => succ_eq inf (ccc.collects inf),?_⟩
  intro κ inf f p cv
  have b := covered_bound inf (ccc.collects inf) cv (slot P (κ := Order.succ κ))
    (fun i => mem_lt i.toOrd.property p) (fun _ _ _ _ e => slot_eq e)
  exact (Order.lt_succ κ).not_ge ((mk_ord_toType _).ge.trans b)

theorem finite_uncollapsed (h : Uncollapsed P) : FiniteLevels P := by
  refine ⟨fun κ inf => successor_preserved inf (h _ (inf.trans_lt (Order.lt_succ κ))),?_⟩
  intro κ inf f p cv
  let μ := Order.succ κ
  have mem (i : Index μ) : (slot P i ∈ᴮ ground P μ.ord).atCond p := mem_lt i.toOrd.property p
  let F (j : Index κ) (i : Index μ) := bSet.pair (slot P i) (slot P j) ∈ᴮ f
  refine no_partial (p := p) (h _ (inf.trans_lt (Order.lt_succ κ))) (Order.lt_succ κ) F ?_ ?_
  · intro q l j i k u v
    exact slot_eq (cv.2 _ _ j q l (Value.down _ l (mem i)) (Value.down _ l (mem k)) u v)
  · exact fun i => (some_at ..).mpr (cv.1 _ p le_rfl (mem i))



open Language

theorem overH_levels {U E : Type} [Fintype U] [Fintype E] (lev : FiniteLevels P)
    (cap : Collects (FiniteHeight.base m) P) (φ : PiTwo U E) :
    boolean_realize_sentence (_root_.V (Value P)) (overH m φ) =
      truth φ.relative (fun _ => domain (FiniteHeight.base m) P) := by
  unfold overH
  change evalF (P := P) DVec.nil _ = _
  rw [select _ (ground P (aleph m).ord) _ _
    (fun y => level_of m (fun i _ => lev.successor _ (aleph0_le_aleph i)) (DVec.cons y DVec.nil) 0)]
  exact claim_eq (aleph0_le_aleph _) cap _ _ rfl φ

end Continuum.SmallName.Internal
end
