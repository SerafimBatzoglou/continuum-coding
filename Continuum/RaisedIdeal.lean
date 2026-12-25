import Continuum.RaisedTags

/-! # The two ideal formulas on the adjusted domain, with K as the only parameter -/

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

variable {x y : Obj P} {D : Obj P → Value P}

def query (m : ℕ) (x : Obj P) (φ : Existential Bool) (D : Obj P → Value P) :=
  existsIn (Ideal.inputs (topSet P m) x) φ D

theorem query_subst {φ : Existential Bool} (e : (x =ᴮ y).atCond p)
    (h : (query m x φ D).atCond p) : (query m y φ D).atCond p := by
  rw [query,existsIn,some_at] at h ⊢
  intro q l
  obtain ⟨r,k,t,a,g⟩ := h q l
  refine ⟨r,k,t,a,truth_subst _ g ?_⟩
  rintro (_|(_|_))
  · exact eq_refl _ _
  · exact eq_refl _ _
  · exact Value.down _ (k.trans l) e

theorem tag_sub (basis : Batch.Basis P n 0) {s : Bool} (h : (query (n+1) x (Ideal.tagged F s) D).atCond p) :
    (x ⊆ᴮ topSet P (n+1)).atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨r,k,bag,_,g⟩ := (some_at ..).mp h q l
  obtain ⟨v,u,t,a⟩ := read_vec _ (tagBody F s) g r le_rfl
  rw [tag_body (F := F) s x bag t] at a
  obtain ⟨o,j,_,_,_,_,_,b⟩ := lookup_sound basis a.2 v le_rfl
  exact ⟨o,j.trans (u.trans k),b.2.1⟩

def stat (m : ℕ) (x : Obj P) := internalTag ((points P m).trace x)

theorem Interprets.query_tag (h : Interprets F B)
    (admits : ∀ y, Packed (width (n+1)) y → D y = ⊤) (s : Bool) (x : Obj P) :
    (query (n+1) x (Ideal.tagged F s) D).atCond q ↔
    (x ⊆ᴮ topSet P (n+1) ⊓ sign s (stat (n+1) x)).atCond q := by
  let X := (points P (n+1)).trace x
  have t : (query (n+1) (write X).val (Ideal.tagged F s) D).atCond q ↔
      (sign s (stat (n+1) x)).atCond q := by
    rw [query,tag_lookup h.basis s (write X) D admits,h.tags s (write X),
      inf_at,and_iff_right (write_sub _ _),subsetRead,write,Coordinates.trace_write]
    rfl
  constructor
  · intro a
    have g := tag_sub h.basis a
    exact ⟨g,t.mp (query_subst (local_set g) a)⟩
  · intro a
    exact query_subst (eq_flip (local_set a.1)) (t.mpr a.2)

theorem no_query (F : Language.Matrix (Params m))
    (admits : ∀ y, Packed (width m) y → D y = ⊤) (x : Obj P) :
    query m x (Ideal.no F) D =
      (x ⊆ᴮ topSet P m)ᶜ ⊔ query m x (Ideal.tagged F true) D := by
  let w := levels P m 0
  have dw : D w = ⊤ := admits _ (levels_small _)
  have full : (⨆ w, D w) = ⊤ := top_unique (le_iSup_of_le w dw.ge)
  unfold query existsIn
  simp only [Ideal.no,truth_or,Compiled.t_neg,truth_sub,Language.Matrix.add_some,
    inf_sup_left,iSup_sup_eq,← iSup_inf_eq,full,top_inf_eq]
  rfl



def nonstationary (m : ℕ) (x : Obj P) := x ⊆ᴮ topSet P m ⊓ (stat m x)ᶜ

theorem Interprets.delta_one (h : Interprets F B)
    (admits : ∀ y, Packed (width (n+1)) y → D y = ⊤) (x : Obj P) :
    ((query (n+1) x (Ideal.yes F) D).atCond q ↔ (nonstationary (n+1) x).atCond q) ∧
    ((query (n+1) x (Ideal.no F) D).atCond q ↔ ((nonstationary (n+1) x)ᶜ).atCond q) := by
  refine ⟨h.query_tag admits false x,?_⟩
  rw [no_query _ admits,imp_at,nonstationary,compl_inf,compl_compl,imp_at]
  constructor
  · intro g r k t
    exact ((h.query_tag admits true x).mp (g r k t)).2
  · intro g r k t
    exact (h.query_tag admits true x).mpr ⟨t,g r k t⟩

theorem hereditary_eq (s : Batch.Basis P n 0) (x : Obj P) :
    hereditary (Batch.height (n+2)) x = x ∈ᴮ domain (width (n+1)) P := by
  have eq : SmallName.Internal.small x (ground P (width (n+1)).ord) =
      x ∈ᴮ domain (width (n+1)) P := by
    apply le_antisymm
    · exact fun p t => domain_at (infinite _) (s.collect _ le_rfl) x
        ((SmallName.Internal.small_iff ..).mp t)
    rw [← Batch.adjusted_size (infinite _) (height_le _) (s.collect _ le_rfl)
      (s.levels.collapsed _ le_rfl)]
    exact small_mono (height_le _)
  rw [hereditary,Batch.height,← eq]
  apply le_antisymm
  · exact iSup_le fun _ => iSup_le fun l => small_mono (Order.lt_succ_iff.mp l)
  exact le_iSup_of_le (width (n+1)) (le_iSup_of_le (Order.lt_succ _) le_rfl)



theorem admits (s : Batch.Basis P n 0) (x : Obj P) (a : Packed (width (n+1)) x) :
    hereditary (Batch.height (n+2)) x = ⊤ := by
  rw [hereditary_eq s]
  exact top_unique fun p _ => a.in_domain_at (infinite _) (s.collect _ le_rfl) le_rfl p

def Defines (F : Language.Matrix (Params m)) (P : Type) [Preorder P] [Nonempty P] :=
  ∀ x : Obj P,
    existsIn (Ideal.inputs (topSet P m) x) (Ideal.yes F) (hereditary (Batch.height (m+1))) =
      nonstationary m x ∧
    existsIn (Ideal.inputs (topSet P m) x) (Ideal.no F) (hereditary (Batch.height (m+1))) =
      (nonstationary m x)ᶜ

theorem Interprets.ideal (s : Interprets F B) : Defines F P :=
  fun x => ⟨Value.ext fun _ => (s.delta_one (admits s.basis) x).1,
    Value.ext fun _ => (s.delta_one (admits s.basis) x).2⟩

open Fol
open Values (Jech32 Jech615)

theorem successor_ideal (h : 3 ≤ n+2) (cb : Jech32) (mc : Jech615)
    (rule : Batch.Fact3Over) (club : Jech113aOver) :
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R), Batch.AdjustedLevels R (n+1) ∧
      boolean_realize_sentence (_root_.V (Value R)) (overH (n+1) (Unified.sigma (n+2) h)) = ⊤ ∧
      boolean_realize_sentence (_root_.V (Value R)) (powerEq 0 (n+2)) = ⊤ ∧
      boolean_realize_sentence (_root_.V (Value R)) (powerEq n (n+2)) = ⊤ ∧
      boolean_realize_sentence (_root_.V (Value R)) (powerEq (n+1) (n+2)) = ⊤ ∧
      Defines (Tower.Syntax.matrix (n := n) (by omega)) R := by
  obtain ⟨Q,_,_,_,t,T,D,ne,Y,_,w,key,_⟩ :=
    Batch.Arrays.written_literals n (by omega) cb mc rule club
  exact ⟨D.Cond,_,ne,w.basis.levels,written_sigma w key h,w.plateau _ (by omega),
    w.plateau _ (by omega),w.plateau _ (by omega),(realizes w key (by omega)).ideal⟩

end Continuum.FiniteHeight.Raised
end
