import SingularAdaptLimit
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt
open Continuum Value Cardinal Set Preparation Preparation.Batch BooleanTest
open Iteration.Prescribe (compose)
local notation "H₁" => Continuum.Index ℵ₁
local notation "Ix" => Continuum.Index
variable {P R I J S : Type} [Preorder P] [Preorder R] [Preorder S]
  {π : Projection R P} {p : P} {r : R} {θ ρ κ τ : Cardinal.{0}}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

local notation "height" => Continuum.Preparation.Batch.height

open Singular.Wide.First (band bandSing bandCof baseLt step stepLt nextStep zeroStep reaches)
open StationaryName
open Diagram (O)
variable {n m : ℕ}

open SmallName Internal Language
open FiniteHeight.Template.Boolean
variable [Nonempty P] {q : P} {α : Type}
theorem escape_graph (s : Bounds top P) {i : ℕ}
    {a : Ordinal.{0}} (h : a < (level (i+1)).ord) (r : P) :
    ∃ f : Obj P, Packed (top) f ∧
      (inj (ground P a) (ground P (level i).ord) f).atCond r := by
  have b : #a.ToType ≤ outer i := by rw [mk_toType,Ordinal.card_le_iff]; exact h
  obtain ⟨H⟩ := s.targets i b
  rw [ground_eq P a]
  have sz := b.trans (smaller i |>.le)
  refine ⟨_,Packed.of_members infTop ?_ ?_,(cover_iff ..).mpr (H.covers _ r)⟩
  · change #(a.ToType × Ix (level i)) ≤ top
    rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,mk_ord_toType]
    exact (mul_le_mul' sz ((short i).le)).trans_eq (mul_eq_self (infTop))
  intro j
  refine Packed.pair (infTop) (Packed.ground_packed (infTop) _ ?_) (Packed.ground_packed infTop _
    ((Ordinal.card_le_card j.2.toOrd.property.le).trans ((card_ord _).le.trans (short i).le)))
  exact (Ordinal.card_le_card j.1.toOrd.property.le).trans ((mk_toType a).ge.trans sz)

theorem barrier (s : Bounds top P) {i : ℕ} (f : Obj P) (p : P) :
    ¬ CoveredAt (level i) (ground P (level (i+1)).ord) f p := by
  intro cv
  let μ := level (i+1)
  let κ := level i
  have mem (i : Continuum.Index μ) : (slot P i ∈ᴮ ground P μ.ord).atCond p := mem_lt i.toOrd.property p
  let F (j : Continuum.Index κ) (i : Continuum.Index μ) := bSet.pair (slot P i) (slot P j) ∈ᴮ f
  refine no_partial (p := p) (s.preserve i) (up i) F ?_ ?_
  · intro q l j i k u v
    exact slot_eq (cv.2 _ _ j q l (Value.down _ l (mem i)) (Value.down _ l (mem k)) u v)
  · exact fun i => (some_at ..).mpr (cv.1 _ p le_rfl (mem i))

theorem next_card (s : Bounds top P) {i : ℕ} {x k z : Obj P}
    (sz : Packed (top) x) (prev : (k =ᴮ ground P (level i).ord).atCond p)
    (ord : (ordinalValue x).atCond p) (ls : (lists x k z).atCond p)
    (no : ∀ f : Obj P, Packed (top) f → ∀ q ≤ p, ¬ (inj x k f).atCond q) :
    (x =ᴮ ground P (level (i+1)).ord).atCond p := by
  have cut := s.ordinal sz ord
  apply Value.regular
  intro q d
  obtain ⟨r,g,a,_,e⟩ := (mem_ground ..).mp cut q d
  have rp := g.trans d
  rcases lt_trichotomy a (level (i+1)).ord with h|h|h
  · obtain ⟨f,b,u⟩ := escape_graph s (i := i) h r
    exact False.elim (no f b r rp
      (inj_subst (eq_flip e) (eq_flip (Value.down _ rp prev)) u))
  · exact ⟨r,g,h ▸ e⟩
  · have m := mem_subst (eq_refl _ _) (eq_flip e) (mem_lt h r)
    have a := (imp_at ..).mp ((all_at ..).mp ls _) r rp m
    obtain ⟨v,u,f,_,ii⟩ := (some_at ..).mp a r le_rfl
    have b := inj_subst (eq_refl _ _) (Value.down _ (u.trans rp) prev) ii
    exact False.elim (barrier s (i := i) f _ ((cover_iff ..).mp b))


end Singular.Signal.Adapt
end
