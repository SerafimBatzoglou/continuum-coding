import Continuum.RaisedReply

/-! # The closed hereditary sentence on the full adjusted iteration -/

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

theorem trees (cap : CollectsAt (width m) P) {I : Type} [Fintype I] (y : I → Entry m P) (p : P) :
    ∃ r ≤ p, ∃ t : I → Tree (width m) P, ∀ i,
      ((y i).val =ᴮ (t i).name.interpretation).atCond r := by
  classical
  suffices h : ∀ s : Finset I, ∃ r ≤ p, ∃ t : I → Tree (width m) P, ∀ i ∈ s,
      ((y i).val =ᴮ (t i).name.interpretation).atCond r by
    obtain ⟨r,l,t,u⟩ := h Finset.univ
    exact ⟨r,l,t,fun i => u i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨p,le_rfl,fun _ => .node ∅ (fun j => j.property.elim)
      (fun j => j.property.elim),by simp⟩
  | @insert a s _ ih =>
    obtain ⟨r,l,t,u⟩ := ih
    have m := (y a).property.in_domain_at (infinite m) cap le_rfl r
    obtain ⟨v,k,b,e⟩ := (family_mem ..).mp m r le_rfl
    refine ⟨v,k.trans l,Function.update t a b,?_⟩
    intro i hi
    by_cases eq : i = a
    · rw [eq,Function.update_self]
      exact e
    · rw [Function.update_of_ne eq]
      exact Value.down _ k (u i ((Finset.mem_insert.mp hi).resolve_left eq))

theorem at_height (s : Interprets F B) :
    truth (sentence F).relative (fun _ => domain (width (n+1)) P) = ⊤ := by
  rw [domain,relative_truth]
  apply top_unique
  intro p _
  apply (all_at ..).mpr
  intro a
  apply (some_at ..).mpr
  intro q l
  let x : U (n+1) → Entry (n+1) P :=
    fun i => ⟨_,subtree (infinite _) (a i).name⟩
  obtain ⟨r,k,y,h⟩ := answer s x p q l
  obtain ⟨v,b,t,e⟩ := trees (s.basis.collect _ le_rfl) y r
  refine ⟨v,b.trans k,t,truth_subst _ (Value.down _ b h) ?_⟩
  rintro (i|i)
  · exact eq_refl _ _
  · exact e i

open Fol

theorem closed (s : Interprets F B) :
    boolean_realize_sentence (_root_.V (Value P)) (overH (n+1) (sentence F)) = ⊤ := by
  have lev := s.basis.levels
  rw [overH_by (ground P (Batch.height (n+1)).ord) (domain (width (n+1)) P)
    (fun y => lev.identify (Nat.le_succ _) (DVec.cons y DVec.nil) 0)
    (Batch.adjusted_size (infinite _) (height_le _) (s.basis.collect _ le_rfl)
      (lev.collapsed _ le_rfl))]
  exact at_height s

open Iteration (Plan)
open Iteration.Prescribe (LabelsAt)
open Iteration.Blocks (Entries full)
open Batch (Rows FinalBase Places Written priorPlan)
variable {V₀ : Type} {L : LabelsAt P V₀} {t : Rows n P}
    {T : Iteration.Trees (FinalBase n L) (Places n)} {D : Plan T}
    [Nonempty D.Cond] {Y : Entries D}

theorem written_sigma (w : Written t D Y) (key : Batch.Arrays.LiteralValues (t.move (priorPlan D)))
    (h : 3 ≤ n+2) :
    boolean_realize_sentence (_root_.V (Value D.Cond)) (overH (n+1) (Unified.sigma (n+2) h)) = ⊤ :=
  closed (realizes w key (by omega))

end Continuum.FiniteHeight.Raised
end
