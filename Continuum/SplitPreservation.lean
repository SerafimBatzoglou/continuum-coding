module

public import Continuum.PreparationSteps
public import Continuum.NamedGroups
public import Continuum.TowerKey

/-! # The extra chain condition at height two and the first forcing of §10 -/

@[expose] public section
noncomputable section
namespace Continuum
open Cardinal Set LevelTree FiniteHeight

variable {P : Type} [Preorder P] {ρ : Cardinal.{0}}

def BranchDecisions.of_ground {T : LevelTree ρ} (p : P) (h : T.HasBranch) :
    BranchDecisions T p := by
  let f := h.choose
  have ok : T.Branch f := h.choose_spec
  exact {
    D := fun i x _ => x = f i
    dense := fun i q _ => ⟨q,le_rfl,_,rfl⟩
    level := by rintro i _ _ rfl; exact ok.1 i
    unique := by rintro _ _ _ _ _ rfl rfl _; rfl
    coherent := by rintro i j _ _ _ _ l rfl rfl _; exact ok.2 l }

theorem BranchDecisions.excluded {T : LevelTree ρ} {p : P}
    (D : BranchDecisions T p) (split : T.Splitting)
    (cc : ChainCondition ρ (P × T.Node)) : False := by
  obtain ⟨f,y,_,bad⟩ := D.alternatives split (le_refl p)
  obtain ⟨i,j,ne,q,l,r⟩ := cc (fun k => (f k,y k))
  exact bad i j ne ⟨q.1,l.1,r.1⟩ ⟨q.2,l.2,r.2⟩

namespace Preparation

variable {m : ℕ} {B : Set Mu}

def requested (a : Set (Points 1)) : Set Mu :=
  range fun l => Tower.Syntax.mu (Tower.tag (l,Tower.digit a l))

theorem requested_iff (a : Set (Points 1)) (j : Points 1) :
    Tower.Syntax.mu j ∈ requested a ↔ ∃ l, Tower.tag (l,Tower.digit a l) = j :=
  ⟨fun ⟨l,h⟩ => ⟨l,Tower.Syntax.mu.injective h⟩,
    fun ⟨l,h⟩ => ⟨l,congrArg Tower.Syntax.mu h⟩⟩

theorem first_step (hm : 2 ≤ m) (B : Set Mu) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (pow : 2 ^ base m = base (m+1)) : BeforeSelection m 1 (A.SplitOrder B) := by
  have arith : Lower 1 := by
    intro i h
    obtain rfl : i = 0 := by omega
    simpa [base] using ch
  have kn : PairKnaster (base (1+1)) (A.SplitOrder B) := by
    rw [← succ,Tower.Syntax.first_eq,succ_mu]
    exact A.pairKnaster ch
  have sz : #(A.SplitOrder B) ≤ base (m+1) :=
    (Size.splitting B ch).trans (by simpa [base] using mono (show 2 ≤ m+1 by omega))
  have cl : ShortClosed (base 1) (A.SplitOrder B) := by
    rw [Tower.Syntax.first_eq]
    exact A.shortClosed
  exact ⟨keeps (by omega) (Tower.regular 0) arith pow cl
    (cc_of_knaster (Tower.inf _) kn) (DenseSize.of_size sz),kn⟩

theorem bottom_after_first {I : Type} {L : I → LevelTree ℵ₁}
    (indep : Independent ℵ₀ L) {u : Set I} (finite : u.Finite) :
    PreservesCC ℵ₁ (A.SplitOrder B) (Slice L u) :=
  PreservesCC.closed regular_mu A.shortClosed
    (indep u (lt_aleph0_iff_set_finite.mpr finite))

/-- Exactly at κ the splitting forcing uses the extra κ-cc from
the last descent. At greater heights it only uses absence of a branch. -/
theorem upper_after_first (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    {j : ℕ} (lo : 2 ≤ j) {T : LevelTree (base j)} (split : T.Splitting)
    (none : ¬ T.HasBranch) (extra : j = 2 → ChainCondition (base j) T.Node)
    {p : A.SplitOrder B} (D : BranchDecisions T p) : False := by
  have kn : PairKnaster (base 2) (A.SplitOrder B) := by
    rw [show base 2 = ℵ_ 2 by simp [base]]
    exact A.pairKnaster ch
  rcases lo.eq_or_lt with rfl|lt
  · exact D.excluded split (kn.product_cc (extra rfl))
  · have reg : RegularHeight (base j) := by
      cases j with
      | zero => omega
      | succ i => exact Tower.regular i
    exact none (D.ground_of_cc (cc_of_knaster (Tower.inf _) kn)
      (Tower.inf _) reg (strict lt))

end Continuum.Preparation
end
