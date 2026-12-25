import Continuum.RaisedMatrix

/-! # Reading the scheduled rows and escaping every small collection of reals -/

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

/-- The three consequences of the schedule needed to answer the universal block. -/
structure Interprets (F : Language.Matrix (Params (n+1)))
    (B : NodeAt (n+2) → Name (Batch.height (n+1)) P) : Prop where
  basis : Batch.Basis P n 0
  matrix : ∀ j X d p, (⨆ w, atRow F j X d w).atCond p ↔
    ∀ k, Same p (row X d k) (row (B j) (internalTag (B j)) k)
  onto : ∀ (X : Name (Batch.height (n+1)) P) p, ∃ q ≤ p, ∃ j, ∀ k, Same q (B j k) (X k)
  lower : ∀ (I : Type), #I ≤ width (n+1) → ∀ (A : I → ℕ → Value P) p, ∃ q ≤ p,
    ∃ x : ℕ → Value P, ∀ i r, r ≤ q → ¬ ∀ k, Same r (x k) (A i k)

open Iteration (Plan)
open Iteration.Prescribe (LabelsAt)
open Iteration.Blocks (Entries full)
open Batch (Rows FinalBase Places Written priorPlan)
variable {V₀ : Type} {L : LabelsAt P V₀} {t : Rows n P}
    {T : Iteration.Trees (FinalBase n L) (Places n)} {D : Plan T}
    [Nonempty D.Cond] {Y : Entries D}

theorem realizes (w : Written t D Y) (key : Batch.Arrays.LiteralValues (t.move (priorPlan D)))
    (h : 2 ≤ n+1) : Interprets (Tower.Syntax.matrix h) (full Y) := by
  refine ⟨w.basis,fun j => matrix_iff w.decoded key (w.basis.collect _ le_rfl) h j _ _
    (w.exact j),w.recorded.onto,?_⟩
  intro I sz A p
  obtain ⟨H⟩ := w.basis.collapsed (n+1) (by omega) _ sz
  obtain ⟨q,l,b,u⟩ := w.lower (fun j k => H.select (fun i => A i k) j) p
  refine ⟨q,l,Batch.Applies.real D b,?_⟩
  intro i r d a
  obtain ⟨s,e,j,g⟩ := H.onto i r
  apply u j s (e.trans d)
  intro k v f
  exact (a k v (f.trans e)).trans (H.eval (Value.down _ f g) (fun i => A i k)).symm

theorem Interprets.fresh (s : Interprets F B) (X : Entry (n+1) P) (p : P) :
    ∃ q ≤ p, ∃ x : Entry (n+1) P, (x.val ⊆ᴮ topSet P 0).atCond q ∧
      ((x.val ∈ᴮ X.val)ᶜ).atCond q := by
  obtain ⟨I,sz,g,cl,i,hi⟩ := X.property
  let A := Coordinates.nat P
  obtain ⟨q,l,r,h⟩ := s.lower I sz (fun j => A.trace (g j)) p
  have inf := infinite (n+1)
  have small : Packed (width (n+1)) (A.write r) :=
    A.packed_write inf (mk_nat.le.trans inf) (fun k => Packed.ground_packed inf _
      ((Ordinal.card_le_card (Ordinal.natCast_lt_omega0 k).le).trans
        (Ordinal.card_omega0.le.trans inf))) _
  refine ⟨q,l,⟨_,small⟩,?_,?_⟩
  · rw [topSet,Batch.height,ord_aleph0,subset_unfold',all_at]
    intro z
    apply (imp_at ..).mpr
    intro u _ hz
    apply Value.regular
    intro s l
    obtain ⟨v,d,k,_,a⟩ := (raw_member ..).mp hz s l
    exact ⟨v,d,mem_subst (eq_flip a) (eq_refl _ _) (mem_lt (Ordinal.natCast_lt_omega0 k) v)⟩
  · intro u d a
    change (A.write r ∈ᴮ X.val).atCond u at a
    rw [← hi,raw_member] at a
    obtain ⟨v,l,j,_,b⟩ := a u le_rfl
    obtain ⟨t,eq⟩ := cl i j
    rw [← eq] at b
    apply h t v (l.trans d)
    intro k u d
    rw [← A.trace_write r]
    exact (Internal.eq_iff ..).mp b (A.point k) u d

end Continuum.FiniteHeight.Raised
end
