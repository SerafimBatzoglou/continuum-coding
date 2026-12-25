import Continuum.RaisedRows

/-! # Canonical ordinals and arbitrary subset and club names at the last level -/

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

theorem top_family : topSet P m = family (points P m).point := ground_eq ..

theorem write_sub (x : NodeAt m → Value P) (p : P) :
    ((write x).val ⊆ᴮ topSet P m).atCond p := by
  rw [top_family,write,Coordinates.contained]
  trivial

theorem ordinal_below (s : Batch.Basis P n 0) (x : Obj P) (a : Packed (width (n+1)) x)
    (h : (ordinalValue x).atCond p) :
    (x ∈ᴮ ground P (Batch.height (n+2)).ord).atCond p := by
  rw [← s.levels.inside le_rfl,Batch.adjusted_size (infinite _) (height_le _)
    (s.collect _ le_rfl) (s.levels.collapsed _ le_rfl)]
  exact ⟨h,a.in_domain_at (infinite _) (s.collect _ le_rfl) le_rfl p⟩

theorem local_ord (s : Batch.Basis P n 0) (x : Entry (n+1) P) (h : (ordinalValue x.val).atCond p) :
    dense p fun q => ∃ j : NodeAt (n+2), (x.val =ᴮ (atOrd P (n+1) j).val).atCond q := by
  have a := ordinal_below s x.val x.property h
  rw [ground_eq,family_mem] at a
  exact a

theorem local_set {x : Obj P} (h : (x ⊆ᴮ topSet P m).atCond p) :
    (x =ᴮ (write ((points P m).trace x)).val).atCond p := by
  rw [top_family] at h
  exact (points P m).reconstruct _ h (fun _ _ _ => Iff.rfl)

theorem set_ext {x y : NodeAt m → Value P} (h : ∀ i, Same p (x i) (y i)) :
    ((write x).val =ᴮ (write y).val).atCond p := by
  have a := write_sub x p
  rw [top_family] at a
  apply (points P m).reconstruct _ a
  intro i q l
  change _ ↔ ((points P m).trace ((points P m).write x) i).atCond q
  rw [Coordinates.trace_write]
  exact (h i q l).symm

open SmallName.Compiled (slot_mem const_neg)
omit [Nonempty P] in
theorem approximate (c : NodeAt m → Value P) (i : NodeAt m) :
    (⨅ j : Iio i, ⨆ k : Iio i, Value.const P (j.val < k.val) ⊓ c k.val) =
      ⨅ j, ⨅ _ : j < i, ⨆ k : Ioo j i, c k.val := by
  apply Value.ext
  intro p
  simp only [all_at,some_at]
  constructor
  · intro h j l q d
    obtain ⟨r,t,k,a,b⟩ := h ⟨j,l⟩ q d
    exact ⟨r,t,⟨k.val,a,k.property⟩,b⟩
  · intro h j q d
    obtain ⟨r,t,k,b⟩ := h j.val j.property q d
    exact ⟨r,t,⟨k.val,k.property.2⟩,k.property.1,b⟩

theorem club_truth (v : α → Obj P) (c k : α) (h : v k = topSet P m) :
    truth (FiniteHeight.club c k) v =
      v c ⊆ᴮ topSet P m ⊓ club ((points P m).trace (v c)) := by
  let o := (Batch.height m).ord
  have e : v k = family (below P o) := h.trans (ground_eq ..)
  rw [FiniteHeight.club,t_and,truth_sub,h,t_and,truth_all_family _ _ _ _ e,
    truth_all_family _ _ _ _ e]
  congr 1
  change _ = club (fun i => below P o i ∈ᴮ v c)
  rw [club]
  congr 1
  · apply iInf_congr
    intro i
    rw [truth_ex _ _ _ _ (show add v _ (some k) = _ from e)]
    simp only [t_and,t_neg,t_mem,Language.Matrix.add_none,Language.Matrix.add_some,
      slot_mem,const_neg]
    exact unbounded (fun j => below P o j ∈ᴮ v c) i
  · apply iInf_congr
    intro i
    rw [truth_imp,t_and,bex_cut i (add v (below P o i)) none _ rfl,
      ball_cut i (add v (below P o i)) none _ rfl]
    simp only [t_mem,Language.Matrix.add_none,Language.Matrix.add_some]
    have u := approximate (fun j => below P o j ∈ᴮ v c) i
    rw [← u]
    congr 3
    apply iInf_congr
    intro j
    rw [bex_cut i (add (add v (below P o i)) (below P o j.val)) (some none) _ rfl]
    simp only [t_and,t_mem,Language.Matrix.add_none,Language.Matrix.add_some,slot_mem]

theorem hit_iff {x c : Obj P} {Y : NodeAt m → Value P}
    (e : (x =ᴮ (write Y).val).atCond p) :
    (hitValue x c).atCond p ↔ (⨆ i, Y i ⊓ (points P m).trace c i).atCond p := by
  rw [hitValue,some_at,some_at]
  constructor
  · intro h q l
    obtain ⟨r,k,y,a,b⟩ := h q l
    have u := mem_subst (eq_refl _ _) (Value.down _ (k.trans l) e) a
    obtain ⟨s,d,i,w,t⟩ := (raw_member ..).mp u r le_rfl
    exact ⟨s,d.trans k,i,w,mem_subst t (eq_refl _ _) (Value.down _ d b)⟩
  · intro h q l
    obtain ⟨r,k,i,a,b⟩ := h q l
    have u : ((points P m).trace (write Y).val i).atCond r := by
      rw [write,Coordinates.trace_write]
      exact a
    exact ⟨r,k,_,mem_subst (eq_refl _ _) (eq_flip (Value.down _ (k.trans l) e)) u,b⟩

def clubValue (m : ℕ) (c : Obj P) :=
  c ⊆ᴮ topSet P m ⊓ club ((points P m).trace c)

theorem write_club (C : NodeAt m → Value P) :
    (clubValue m (write C).val).atCond p ↔ ClubAt C p := by
  rw [clubValue,inf_at,and_iff_right (write_sub C p),write,Coordinates.trace_write,
    club_iff]

theorem meets_of_stationary {x c : Obj P} {Y : NodeAt m → Value P}
    (e : (x =ᴮ (write Y).val).atCond p)
    (st : StationaryAt Y p) (h : (clubValue m c).atCond p) : (hitValue x c).atCond p :=
  (hit_iff e).mpr (st p le_rfl _ ((club_iff _).mp h.2))
end Continuum.FiniteHeight.Raised
end
