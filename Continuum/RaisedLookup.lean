import Continuum.RaisedSole

/-! # Soundness of a one-parameter lookup with an arbitrary ambient witness -/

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
    {a : Fin (n+2) → α} {b : Fin (n+1) → α} {v : α → Obj P}

theorem raw_at (F : Language.Matrix (Params m)) (i x d bag : Obj P)
    (a : Fin (m+1) → Obj P) (b : Fin m → Obj P) (t : Fin 3 → Obj P) (p : P) :
    let v := lookupEnv (topSet P m) i x d bag a b t
    (truth (Lookup.raw F) v).atCond p ↔
      (truth (FiniteHeight.check (cardLoc m) (listLoc m)) v).atCond p ∧
      (a (Fin.last m) =ᴮ topSet P m).atCond p ∧ TransitiveAt (t 1) p ∧
      CoveredAt (Batch.height m) (t 1) (t 2) p ∧ (i ∈ᴮ t 1).atCond p ∧ (x ∈ᴮ t 1).atCond p ∧
      (d ∈ᴮ t 1).atCond p ∧ (t 0 ∈ᴮ t 1).atCond p ∧ (truth (rawGraph F) v).atCond p := by
  dsimp only
  rw [← transitive_iff,← cover_iff]
  simp only [Lookup.raw,Compiled.t_and,Compiled.t_mem,Compiled.t_eq,truth_trans,truth_inj,
    inf_at]
  rfl

theorem read_cover (s : Batch.Basis P n 0) {z f x : Obj P} (tr : TransitiveAt z p)
    (cov : CoveredAt (Batch.height (n+1)) z f p) (mem : (x ∈ᴮ z).atCond p) :
    dense p fun r => ∃ a : Entry (n+1) P, (x =ᴮ a.val).atCond r := by
  have t : (x ∈ᴮ domain (width (n+1)) P).atCond p := by
    rw [← Batch.adjusted_size (infinite _) (height_le _) (s.collect _ le_rfl)
      (s.levels.collapsed _ le_rfl),SmallName.Internal.small_iff]
    intro q l
    exact ⟨q,le_rfl,z,f,Value.down _ l mem,
      (transitive_iff ..).mp (Value.down _ l ((transitive_iff ..).mpr tr)),
      (cover_iff ..).mp (Value.down _ l ((cover_iff ..).mpr cov))⟩
  intro q l
  obtain ⟨r,k,w,s,e⟩ := small_local (infinite _) t q l
  exact ⟨r,k,⟨w,s⟩,e⟩

theorem lookup_sound (basis : Batch.Basis P n 0) {i x d bag : Obj P}
    (h : (truth (Lookup.formula F).check (add (Lookup.params (topSet P (n+1)) i x d) bag)).atCond p) :
    dense p fun r => ∃ j e w : Entry (n+1) P, (i =ᴮ j.val).atCond r ∧ (d =ᴮ e.val).atCond r ∧
      (rowValue F j.val x e.val w.val).atCond r := by
  intro q l
  obtain ⟨r,k,a,g⟩ := read_vec _ _ h q l
  obtain ⟨s,u,b,c⟩ := read_vec _ _ g r le_rfl
  obtain ⟨o,y,t,z⟩ := read_vec _ _ c s le_rfl
  obtain ⟨ok,last,tr,cov,hi,_,hd,hw,graph⟩ := (raw_at F i x d bag a b t o).mp z
  have levelsEq := sole_value basis ok last
  obtain ⟨v,f,j,ej⟩ := read_cover basis tr cov hi o le_rfl
  obtain ⟨w,bw,e,ee⟩ := read_cover basis tr cov hd v f
  obtain ⟨p',bp,Z,eZ⟩ := read_cover basis tr cov hw w (bw.trans f)
  let t' : Fin 3 → Obj P := ![Z.val,t 1,t 2]
  let V := lookupEnv (topSet P (n+1)) j.val x e.val bag (levels P (n+1)) b t'
  refine ⟨p',bp.trans (bw.trans (f.trans (y.trans (u.trans k)))),j,e,Z,
    Value.down _ (bp.trans bw) ej,Value.down _ bp ee,?_⟩
  have G : (truth (rawGraph F) V).atCond p' := by
    apply truth_subst _ (Value.down _ (bp.trans (bw.trans f)) graph)
    rintro ((((_|(_|_|_|_))|i)|i)|i)
    · exact eq_refl _ _
    · exact eq_refl _ _
    · exact Value.down _ (bp.trans bw) ej
    · exact eq_refl _ _
    · exact Value.down _ bp ee
    · exact Value.down _ (bp.trans (bw.trans f)) (levelsEq i)
    · exact eq_refl _ _
    · fin_cases i
      · exact eZ
      · exact eq_refl _ _
      · exact eq_refl _ _
  rw [rawGraph,graph_truth _ _ _ _ _ _ _ rfl] at G
  exact G
end Continuum.FiniteHeight.Raised
end
