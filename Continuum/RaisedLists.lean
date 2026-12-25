import Continuum.RaisedOutput

/-! # Identifying proposed successor cardinals by escape graphs after the collapses -/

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
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
open Iteration.Final BooleanTest
variable {i n : ℕ} {ρ : Cardinal.{0}}


open Set StationaryName
open Values (at_all at_ex guard_sup guard_inf)
variable {κ μ : Cardinal.{0}}

open Batch.Grove (Bits Proper Branch)
open Tower Tower.Syntax

open Template Template.Boolean

variable {F : Language.Matrix (Params (n+1))}
    {B : NodeAt (n+2) → Name (Batch.height (n+1)) P}
    {i x y d e w u c : Entry (n+1) P}

theorem escape_graph (s : Batch.Basis P n 0) {i : ℕ} (l : i ≤ n+1)
    {a : Ordinal.{0}} (h : a < (Batch.height (i+1)).ord) (r : P) :
    ∃ f : Obj P, Packed (width (n+1)) f ∧
      (inj (ground P a) (ground P (Batch.height i).ord) f).atCond r := by
  have b : #a.ToType ≤ width i := by rw [mk_toType,Ordinal.card_le_iff]; exact h
  obtain ⟨H⟩ := s.levels.collapsed i l _ b
  rw [ground_eq P a]
  have sz := b.trans (Batch.increasing.monotone l)
  refine ⟨_,Packed.of_members (infinite (n+1)) ?_ ?_,(cover_iff ..).mpr (H.covers _ r)⟩
  · change #(a.ToType × NodeAt i) ≤ width (n+1)
    rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,mk_ord_toType]
    exact (mul_le_mul' sz (width_bound l)).trans_eq (mul_eq_self (infinite _))
  intro j
  refine Packed.pair (infinite _) (Packed.ground_packed (infinite _) _ ?_) (packed_point (width_bound l) _)
  exact (Ordinal.card_le_card j.1.toOrd.property.le).trans ((mk_toType a).ge.trans sz)

theorem barrier (s : Batch.Basis P n 0) {i : ℕ} (l : i ≤ n+1) (f : Obj P) (p : P) :
    ¬ CoveredAt (Batch.height i) (ground P (Batch.height (i+1)).ord) f p := by
  intro cv
  let μ := Batch.height (i+1)
  let κ := Batch.height i
  have mem (i : Continuum.Index μ) : (slot P i ∈ᴮ ground P μ.ord).atCond p := mem_lt i.toOrd.property p
  let F (j : Continuum.Index κ) (i : Continuum.Index μ) := bSet.pair (slot P i) (slot P j) ∈ᴮ f
  refine no_partial (p := p) (s.levels.preserved _ l) (Batch.height_strict (Nat.lt_succ_self i)) F ?_ ?_
  · intro q l j i k u v
    exact slot_eq (cv.2 _ _ j q l (Value.down _ l (mem i)) (Value.down _ l (mem k)) u v)
  · exact fun i => (some_at ..).mpr (cv.1 _ p le_rfl (mem i))

theorem next_card (s : Batch.Basis P n 0) {i : ℕ} (l : i ≤ n+1) {x k z : Obj P}
    (sz : Packed (width (n+1)) x) (prev : (k =ᴮ ground P (Batch.height i).ord).atCond p)
    (ord : (ordinalValue x).atCond p) (ls : (lists x k z).atCond p)
    (no : ∀ f : Obj P, Packed (width (n+1)) f → ∀ q ≤ p, ¬ (inj x k f).atCond q) :
    (x =ᴮ ground P (Batch.height (i+1)).ord).atCond p := by
  have cut := ordinal_below s x sz ord
  apply Value.regular
  intro q d
  obtain ⟨r,g,a,_,e⟩ := (mem_ground ..).mp cut q d
  have rp := g.trans d
  rcases lt_trichotomy a (Batch.height (i+1)).ord with h|h|h
  · obtain ⟨f,b,u⟩ := escape_graph s l h r
    exact False.elim (no f b r rp
      (inj_subst (eq_flip e) (eq_flip (Value.down _ rp prev)) u))
  · exact ⟨r,g,h ▸ e⟩
  · have m := mem_subst (eq_refl _ _) (eq_flip e) (mem_lt h r)
    have a := (imp_at ..).mp ((all_at ..).mp ls _) r rp m
    obtain ⟨v,u,f,_,i⟩ := (some_at ..).mp a r le_rfl
    have b := inj_subst (eq_refl _ _) (Value.down _ (u.trans rp) prev) i
    exact False.elim (barrier s l f _ ((cover_iff ..).mp b))

theorem normalize (s : Batch.Basis P n 0) (v : α → Obj P) (a : Fin (n+2) → α) (l : Fin (n+1) → α)
    (sz : ∀ i, Packed (width (n+1)) (v (a i))) (ok : (truth (FiniteHeight.check a l) v).atCond p)
    (no : ∀ f : Entry (n+1) P, ∀ q ≤ p, ¬ (escapeValue (v ∘ a) f.val).atCond q) :
    ∀ i, (v (a i) =ᴮ levels P (n+1) i).atCond p := by
  rw [FiniteHeight.check,truth,inf_at,Batch.wider_omega _ _ (infinite _) (sz 0),
    every_truth] at ok
  intro i
  induction i using Fin.induction with
  | zero =>
    simp only [levels,Fin.val_zero,Batch.height,ord_aleph0]
    exact ok.1
  | succ i ih =>
    have g := ok.2 i
    rw [truth,truth_ordinal,truth,list_truth] at g
    unfold levels
    rw [Fin.val_succ]
    refine next_card s (Nat.le_of_lt i.isLt)
      (sz i.succ) ih g.1 g.2.2 ?_
    intro f sf q d u
    exact no ⟨f,sf⟩ q d ((some_at ..).mpr fun r k => ⟨r,le_rfl,i,Value.down _ k u⟩)

end Continuum.FiniteHeight.Raised
end
