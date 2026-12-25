import Continuum.MissingAdjustment

/-! # Both directions of every literal on the actual prepared and scheduled order -/

noncomputable section
namespace Continuum.Preparation.Batch.Arrays
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Prescribe SmallName Test
open BooleanTest.Game (left_at right_at pick_at)
variable {P R V I J X Y : Type} [Preorder P] [Preorder R] {p q : P}
    {ρ : Projection R P} {m : ℕ} {L : LabelsAt P V}

open Exclusion

open Function Sealing
variable {s : I → Set V} {idx : I → Domain} {a : I → P} {root : Set V}

open Iteration.Prescribe.Whole
open Continuum.Preparation.Colors (Slots support finite Trace trace small uniform left_pre right_pre)
variable {S : Type} {y : I → Set S} {o : Set S}

open Tags Presentation
variable {σ : Projection R (Order P Data)} {C : Rows m (Order P Data)}
    {F : Levels (Whole (codes (array P) C) X Y) R}

open Iteration (Plan)
open Iteration.Blocks (Entries)

theorem upper (prior : Scope P m 1) (s : Scope (Order P Data) m 1)
    (cc : σ.QuotientCC (height 1)) (fix : FixedHead σ (onAll F))
    (j : Index (height 1)) (b : Bool) :
    test R (tag j b) ≤ lit ((C.move σ).key j) b := by
  rw [move_key,← Table.pull_lit]
  intro r h
  change (lit (C.key j) b).atCond (σ.proj r)
  apply Value.regular
  intro p l
  by_contra! bad
  obtain ⟨u,k,g⟩ := σ.lift _ _ l
  obtain ⟨t,d,x,v⟩ := test_at.mp h u k
  exact exclude prior s cc fix x t (fun _ e => bad _ (e.trans ((σ.mono d).trans g))) v

theorem fixes {T : Iteration.Trees (FinalBase m L) (Places m)} (D : Plan T) :
    FixedHead (X := Index (height (m+2)) × ℕ) (Y := Places m) (L := L)
      (priorPlan D) (onAll D.levels) := by
  intro γ a
  apply (D.projection γ).determine
  intro p s g
  change ((D.projection γ).read _).atCond p ↔ _
  rw [(D.projection γ).test g]
  have eq : s.1 = p.val.base := g.1
  change (cone a).atCond (s.1.1.first) ↔ (cone a).atCond (p.val.base.1.first)
  rw [eq]

def ExactTests (t : Rows m R) :=
  ∀ j b, test R (tag j b) = lit (t.key j) b

theorem tests [Nonempty (Order P Data)]
    {T : Iteration.Trees (FinalBase m (codes (array P) C)) (Places m)}
    {D : Plan T} [Nonempty D.Cond] {Y : Entries D}
    (prior : Scope P m 1) (h : C.Done 0) (w : Written C D Y) :
    ExactTests (C.move (priorPlan D)) :=
  fun j b => le_antisymm (upper prior h.scope w.chain (fixes D) j b) (forward D w.basis j b)


open FiniteHeight.Values (Jech32 Jech615)

theorem assembled (m : ℕ) (cb : Jech32) (mc : Jech615) (rule : Fact3Over)
    (club : Jech113aOver) :
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P) (_ : Nonempty (Arrays.Order P Arrays.Data))
      (t : Rows m (Arrays.Order P Arrays.Data))
      (T : Iteration.Trees (FinalBase m (Arrays.codes (Arrays.array P) t)) (Places m))
      (D : Plan T) (_ : Nonempty D.Cond) (Y : Entries D),
      t.Done 0 ∧ Written t D Y ∧ ExactTests (t.move (priorPlan D)) ∧
      ∃ (A : Type) (_ : Preorder A) (_ : Nonempty A) (π : Projection (Arrays.Order P Arrays.Data) A),
        Iterated (m+2) A ∧ Function.Surjective π.proj ∧
        π.QuotientCC (height (m+2)) ∧ KeepsOver (compose (priorPlan D) π) := by
  obtain ⟨Q,ord,ne,non,r,g₀,h,_,⟨A,o,u,π,it,g,c,k⟩,_⟩ := Arrays.first m cb mc rule
  obtain ⟨T,D,e,Y,w⟩ := h.finish cb rule club (Arrays.vertex_bound m)
    (Arrays.codes (Arrays.array Q) _)
  exact ⟨Q,ord,ne,non,_,T,D,e,Y,h,w,tests g₀.scope h w,A,o,u,π,it,g,c,fun κ l p a =>
    w.survives κ l p (k κ l _ a)⟩
end Continuum.Preparation.Batch.Arrays
end
