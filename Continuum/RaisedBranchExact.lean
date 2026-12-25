import Continuum.RaisedSides
import Continuum.NamedGraph

/-! # Branch decisions from the adjusted preparation determine every competing certificate -/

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

omit [Nonempty P] in
theorem transfer_branch {U Z : Batch.Grove.Bits κ P} (b : Branch U p)
    (e : ∀ k x y, Same p (U k x y) (Z k x y)) : Nonempty (Branch Z p) := by
  exact ⟨⟨b.D,b.below,b.dense,fun m => (e _ _ _ _ (b.below m)).mp (b.level m),b.single,
    fun l m n r d f => (e _ _ _ r (d.trans (b.below m))).mp (b.coherent l m n r d f)⟩⟩

omit [Nonempty P] in
theorem ask_exact {Z : Batch.Grove.Bits (Batch.height i) P} {R : Requests i P} {a : Value P}
    (pr : ∀ q, Proper Z q) (exactAt : ∀ q, Nonempty (Branch Z q) ↔ a.atCond q)
    (bits : ∀ k x y b, Same p (R k x y b) (lit (Z k x y) b)) :
    Same p (ask R) a := by
  intro q l
  constructor
  · intro m
    apply Value.regular
    intro r d
    obtain ⟨s,g,U,_,⟨b⟩,h⟩ := m r d
    refine ⟨s,g,(exactAt s).mp (transfer_branch b ?_)⟩
    intro k x y
    exact (reads_iff _ _).mp ((reads_congr (bits k x y) s (g.trans (d.trans l))).mp (h k x y))
  intro h s d
  refine ⟨s,le_rfl,Z,pr s,(exactAt s).mpr (Value.down _ d h),?_⟩
  intro k x y
  exact (reads_congr (bits k x y) s (d.trans l)).mpr
    ((reads_iff _ _).mpr fun _ _ => Iff.rfl)

variable {T : Batch.Rows n P} {Z : Batch.Board (Batch.height (n+1)) P}

theorem cert_exact (r : T.Decoded) (z : EqualBoard p Z (T.Z n))
    (t i : ℕ) (e : i+t=n) (j : NodeAt (n+2)) (a : Value P)
    (exactAt : ∀ q, Nonempty (Branch (Batch.Grove.bits (Batch.labels i) (T.B i j)) q) ↔ a.atCond q) :
    Same p (branchCert Z t i e j) a := by
  induction t generalizing i j a with
  | zero =>
    simp only [Nat.add_zero] at e
    subst i
    rw [branchCert]
    apply ask_exact (r.proper n le_rfl j) exactAt
    intro k x y b
    rw [← r.top]
    exact z.visit _ _
  | succ t ih =>
    have h : i < n := by omega
    rw [branchCert]
    apply ask_exact (r.proper i h.le j) exactAt
    intro k x y b
    exact ih (i+1) (by omega) _ _ (r.pair i h j k x y b)

theorem sides_exact (r : T.Decoded) (z : EqualBoard p Z (T.Z n)) (j : NodeAt (n+2))
    (X Y : NodeAt (n+1) → Value P) (b d : Value P)
    (g : ∀ k x, Batch.Grove.Exact (T.B 0 (Batch.bottom n (j,k,x))) (lit (row Y d k) x)) :
    (sideTest Z j X b).atCond p ↔ ∀ k, Same p (row X b k) (row Y d k) := by
  rw [sideTest,all_at]
  apply forall_congr'
  intro k
  refine Iff.trans ?_ (reads_iff _ _)
  exact reads_congr (fun x => cert_exact r z n 0 (Nat.zero_add _) _ _
    ((Batch.Grove.Exact.iff_branch (Batch.labels 0)).mp (g k x))) p le_rfl

end Continuum.FiniteHeight.Raised
end
