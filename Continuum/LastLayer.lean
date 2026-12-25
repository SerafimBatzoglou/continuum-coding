import Continuum.BottomVisits

/-! # Preservation through the final iteration and the bottom row values -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points mono strict)
open FiniteHeight.Tower (inf regular)
open Iteration.Prescribe (compose)
variable {P R E : Type} [Preorder P] [Preorder R] {m : ℕ}

open Iteration (Plan)
open Iteration.Prescribe (LabelsAt Combined FinitePart)
open Iteration.Final (Output K Address length)
open StationaryName
variable {G : Arithmetic (base 0) (base 1)}
    {U : Stems m 1 P} {X : Cells 1 P} {W : Cells m P}

theorem Layer.after (h : Layer W G X U) (π : Projection R P) (cc : π.QuotientCC (base 1)) :
    Factored m R ∧ Built R (pullCells π W) G (pullCells π X) (pullTrees π U) := by
  refine ⟨⟨?_,?_⟩,h.tower.lift π h.factor.points G.high h.closed cc le_rfl⟩
  · intro κ l reg
    have le : base 1 ≤ κ := FiniteHeight.Tower.Syntax.first_eq.le.trans
      (succ_aleph0.ge.trans (Order.succ_le_iff.mpr reg.unct))
    exact (h.factor.below _ l reg).lift (widen_quotient G.high reg le h.closed cc)
  · exact (π.quotient_iff (regular m) h.factor.high).mp
      (widen_quotient G.high (regular m) (mono (Nat.succ_pos _)) h.closed cc)

namespace Bottom

abbrev Program (t : TreesAt G U) (L : LabelsAt P Addresses) :=
  trees t L (Output m × ℕ) (Iteration.Final.pick m)

theorem base_bound (l : 2 ≤ m) (sz : #P ≤ length m) (L : LabelsAt P Addresses) :
    #(Base L (Output m × ℕ)) ≤ length m := by
  let f (a : Combined L) := (a.first,a.part)
  have inj : Function.Injective f := by
    rintro ⟨x,u⟩ ⟨y,v⟩ e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl
  have sm : #(FinitePart Addresses) ≤ length m := by
    obtain ⟨e⟩ := (le_def _ _).mp (vertex_size.trans_eq (mk_ord_toType _).symm)
    have j : Function.Injective (Q.push (l := fun _ : Set Addresses => ∅)
        (fun _ => ∅) e) := fun x y h => by
      simpa using congrArg (Q.pull (fun _ : Set Addresses => ∅) e) h
    let _ : Infinite Kappa := aleph0_le_mk_iff.mp
      ((aleph0_le_aleph 2).trans_eq (mk_ord_toType _).symm)
    exact (mk_le_of_injective j).trans ((Q.size.trans_eq (mk_ord_toType _)).trans
      (mono (show 2 ≤ m+1 by omega)))
  have big := inf (m+1)
  exact Iteration.ListName.prod big ((mk_le_of_injective inj).trans
    (Iteration.ListName.prod big sz sm)) (Iteration.ListName.cohen big
      (Iteration.ListName.prod big (mk_ord_toType _).le (mk_le_aleph0.trans big))
      (mk_le_aleph0.trans big))

variable {L : LabelsAt P Addresses}

theorem total_size (z : Layer W G X U) (l : 2 ≤ m) (D : Plan (Program z.current L)) :
    DenseSize (length m) D.Cond := by
  have le := FiniteHeight.Tower.Syntax.first_eq.ge.trans (mono (show 1 ≤ m+1 by omega))
  have addr := Iteration.Blocks.size (inf (m+1)) (mono (Nat.le_succ m))
  exact DenseSize.of_code (Iteration.ListName.code_size le (base_bound l z.size L) addr)
    (fun x : D.Cond => x.val.code) (fun _ _ e => Iteration.Raw.equiv e)

theorem cap (z : Layer W G X U) (D : Plan (Program z.current L)) :
    AntichainBound (base m) D.Cond := by
  have cc := (z.after (start D) (quotient z.closed D)).1.high
  intro s h
  exact Order.lt_succ_iff.mp ((cc.thin h).trans_eq (FiniteHeight.succ _).symm)

variable {n : ℕ} {T : Stems (n+1) 1 P} {Y : Cells (n+1) P}

theorem decode (z : Layer Y G X T) (D : Plan (Program z.current L))
    (tests : ∀ j b, BooleanTest.Eval.test D.Cond
      (FiniteHeight.Tower.Syntax.mu (FiniteHeight.Tower.tag (j,b))) =
      lit (keyName (pullCells (start D) X) j) b) (j A d) :
    FiniteHeight.Tower.Eval.graph D.Cond j A d =
      ⨅ k, Iteration.Final.reads (Iteration.Final.row A d k)
        (lit (D.sideValue (Iteration.Blocks.slot j k))) := by
  obtain ⟨f,h⟩ := z.after (start D) (quotient z.closed D)
  rw [h.graph f.points tests]
  apply iInf_congr
  intro k
  apply congrArg (Iteration.Final.reads _)
  funext b
  exact exact z.closed D (Iteration.Blocks.slot j k) b

end Bottom

end Continuum.Preparation
end
