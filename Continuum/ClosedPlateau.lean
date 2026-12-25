import Continuum.FreshSequence
import Continuum.CohenEquality
import Continuum.Unified

/-! # The forced plateau and the obstruction to a last Cohen product -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open Iteration.Final Tower.Eval BooleanTest.Game

variable {P : Type} [Preorder P] [Nonempty P] {p q : P} {m n : ℕ}
    {F : Language.Matrix (Params m)}

theorem Responds.lower (h : Responds F p) (n : ℕ) :
    (SmallName.Internal.compare (topSet P (m+1)) (bv_powerset (topSet P n))).atCond p := by
  obtain ⟨X,apart⟩ := h.sequence
  rw [topSet,slots,top_family]
  let Y (i : Index m) := enlarge (Nat.zero_le n) (X i)
  exact compare_lower_at _ _ (fun i => (write (Y i)).val)
    (fun i => (Tower.Full.points P n).power (Y i))
    (fun i j q l e => apart i j q l (shrink e))

theorem plateau_of_levels (lev : FiniteLevels P) (cap : Collects (base m) P)
    (h : forcedAt p (overH m (sentence F))) (l : n ≤ m) :
    forcedAt p (powerEq n (m+1)) := by
  have t := responds_of_levels lev cap h
  unfold forcedAt Fol.forced_in
  rw [powerEq_by n (m+1) (κ := base n) (μ := base (m+1))
    (fun y => level_of n (fun i _ => lev.successor _ (aleph0_le_aleph i)) (DVec.cons y DVec.nil) 0)
    (fun y => level_of (m+1) (fun i _ => lev.successor _ (aleph0_le_aleph i))
      (DVec.cons y (DVec.cons (ground P (base n).ord) DVec.nil)) 0),le_cone,inf_at]
  exact ⟨t.upper_local cap l,t.lower n⟩

theorem forced_plateau (ccc : CCC P) (h : forcedAt p (overH m (sentence F))) (l : n ≤ m) :
    forcedAt p (powerEq n (m+1)) :=
  plateau_of_levels (finite_ccc ccc) (ccc.collects (aleph0_le_aleph _)) h l

theorem sigma_plateau (ccc : CCC P) (h : 3 ≤ n)
    (hit : forcedAt p (overH (n-1) (Unified.sigma n h))) (k : ℕ) (l : k < n) :
    forcedAt p (powerEq k n) := by
  obtain ⟨r,rfl⟩ : ∃ r, n = r+3 := ⟨n-3,by omega⟩
  exact forced_plateau ccc hit (show k ≤ r+2 by omega)

/-- No proof object for a separate formal calculus is required. -/
theorem terminal_template {I : Type} (F : Language.Matrix (Params m))
    (large : base m ≤ #I) (p : Cohen.AddReals I) : ¬ forcedAt p (overH m (sentence F)) := by
  intro hit
  let J := I ⊕ Continuum.Index (base (m+2))
  let e : I ↪ J := ⟨Sum.inl,Sum.inl_injective⟩
  have big : base (m+1) < #J :=
    (FiniteHeight.strict (Nat.lt_succ_self (m+1))).trans_le ((mk_ord_toType _).symm.le.trans
      (mk_le_of_injective (show Function.Injective
        (Sum.inr : Continuum.Index (base (m+2)) → J) from Sum.inr_injective)))
  have t := forced_plateau (cohen_ccc J) (cohen large e hit) (Nat.zero_le m)
  exact big.not_ge (many _ (continuum_upper (cohen_ccc J) t))

theorem terminal_sigma {I : Type} (h : 3 ≤ n) (large : base (n-1) ≤ #I)
    (p : Cohen.AddReals I) : ¬ forcedAt p (overH (n-1) (Unified.sigma n h)) := by
  obtain ⟨r,rfl⟩ : ∃ r, n = r+3 := ⟨n-3,by omega⟩
  exact terminal_template _ large p



theorem closed_implication (ccc : CCC P) (h : 3 ≤ n) (k : ℕ) (l : k < n) :
    Fol.boolean_realize_sentence (_root_.V (Value P))
      (Fol.bd_imp (overH (n-1) (Unified.sigma n h)) (powerEq k n) : Fol.sentence L_ZFC) = ⊤ := by
  apply top_unique
  intro p _
  apply (imp_at ..).mpr
  intro q _ e
  exact le_cone.mp (sigma_plateau (p := q) ccc h (le_cone.mpr e) k l)

end Continuum.FiniteHeight.Template.Boolean
end
