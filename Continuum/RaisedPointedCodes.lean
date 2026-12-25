import Continuum.RaisedDecoderOrder
import Continuum.CollapseBackground

/-! # The canonical pair rank in the pointed-relation decoder -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Preparation
open Batch (width height_le infinite height_infinite)
open Values (pointAt at_rank image_value bij_value extFailure downSequence defect Presents RealizesRelation Separated edges)
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and bij imageLt agree)
open Iteration.Final (reads Same reads_iff)
open BooleanTest (lit)


variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α : Type} {p q : P}
variable {Γ : Type 1} {C : Context m Γ} {a b d : Γ → V m}
    {v : C.Slot → Obj P} {x y z r s : Obj P}


def pairs (m : ℕ) : Packing.Block (Batch.height m) (NodeAt m × NodeAt m) :=
  let c := Packing.coord (height_infinite m)
  c.pair c

def origin (m : ℕ) : NodeAt m :=
  Continuum.Index.ofOrd 0 (ord_pos.mpr (aleph0_pos.trans_le (height_infinite m)))

def pairAt (s : Obj P) (i j : NodeAt m) : Value P :=
  pointAt P ((pairs m).rank (i,j)) ∈ᴮ s

theorem named_value (cap : CollectsAt (width m) P) (k : C.Ref (fun _ => top m))
    (r : C.Ref a) (s : C.Ref b) (hk : v k.slot = topSet P m) :
    cert (width m) v (Pointed.named k r s).formula =
      ⨅ i : NodeAt m, ⨅ j, reads (linkValue m (v r.slot) i j) (lit (pairAt (v s.slot) i j)) := by
  let D := Pointed.domain k
  let X := (C.last point).up point
  let Y := (C.bind point).last point
  let W := (C.bind point).bind point
  unfold Pointed.named
  simp only [Context.Code.congr]
  erw [each cap D _ (height_le _) (v := v) hk]
  apply iInf_congr
  intro i
  erw [each cap (D.up point) _ (height_le _) (v := add v (pointAt P i)) hk]
  apply iInf_congr
  intro j
  let w := add (add v (pointAt P i)) (pointAt P j)
  apply Value.ext
  intro p
  have u := at_point (C := W) (v := w) le_rfl (fun z => z.1.2) X (j := i) rfl p
  have t := at_point (C := W) (v := w) le_rfl Prod.snd Y (j := j) rfl p
  have f := single (C := W) (g := Prod.snd) (mono (Nat.le_succ m)) (Tower.inf m)
    ((height_le m).trans (Order.le_succ _)) (height_infinite m) t
  have g := (f.cons (g := fun z => z.1.2) u).rank
  have e := member_iff g ((s.up point).up point) (((r.up point).up point).link X Y)
  simp only [Context.Ref.link,truth_link] at e
  exact e



theorem pair_onto (R : NodeAt m → NodeAt m → Value P) :
    ∃ s : Candidates (width m) P, powerDomain m s.val = ⊤ ∧ (fun i j => pairAt s.val i j) = R := by
  let g : NodeAt m → Value P :=
    Function.extend (pairs m).rank (Function.uncurry R) (fun _ => ⊥)
  refine ⟨write g,top_unique (fun p _ => write_sub g p),?_⟩
  funext i j
  exact (congrFun ((points P m).trace_write g) ((pairs m).rank (i,j))).trans
    ((pairs m).rank.injective.extend_apply _ _ _)

theorem origin_value (P : Type) [Preorder P] [Nonempty P] (m : ℕ) :
    pointAt P (origin m) = ground P 0 := by
  rw [at_rank,origin,Continuum.Index.rank_ofOrd]

theorem pointed_zero (v : C.Slot → Obj P) (p : P) :
    Computes (Pointed.zero C) v (pointAt P (origin m)) p := by
  rw [origin_value]
  have h := numeral_value (C := C) v 0 p
  rw [Nat.cast_zero] at h
  exact ⟨h.small,h.graph⟩

theorem ball_top {n : α} (f : Language.Matrix (Option α)) {w : α → Obj P}
    (h : w n = topSet P m) :
    truth (.all n f) w = ⨅ i : NodeAt m, truth f (add w (pointAt P i)) :=
  truth_all_family _ _ _ _ (h.trans (ground_eq ..))

theorem bex_top {n : α} (f : Language.Matrix (Option α)) {w : α → Obj P}
    (h : w n = topSet P m) :
    truth (Language.Matrix.ex n f) w = ⨆ i : NodeAt m, truth f (add w (pointAt P i)) :=
  truth_ex _ _ _ _ (h.trans (ground_eq ..))

theorem agree_value {g h : Γ → Prop} (f : C.Bounded g) (u : C.Bounded h) (v : C.Slot → Obj P) :
    truth (f.iff u).formula v = agree (truth f.formula v) (truth u.formula v) := by
  simp only [Context.Bounded.iff,Context.Bounded.congr,Context.Bounded.and,Context.Bounded.imp,
    t_and,truth_imp,agree,imp]

end Continuum.FiniteHeight.Raised
end
