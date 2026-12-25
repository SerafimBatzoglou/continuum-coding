import Continuum.EqualHeight

/-! # The cardinal and branch calculations through the splitting array from arbitrary ground -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
open BooleanTest.Game (left_at right_at pick_at)
variable {θ τ ρ : Cardinal.{0}} {P V I X Y : Type} [Preorder P]
  {p q r : P} {s : X → Set V} {idx : X → Index ρ} {W : X → P → Prop} {root : Set V}
variable {R : Type} [Preorder R] {π : Projection R P} {a : R}
open Grove (Node Levels SingleCC Agree branchAt moveTree agree_iff)
variable {B : Levels P θ ρ}

namespace Arrays
open OrderDual
variable {u v w : Order P V}

variable {m : ℕ} {t : Rows m P}

theorem split [Nonempty P] [Nonempty (Order P V)] (sz : #V ≤ width (m+2)) (h : t.Done 0) :
    (ranked P V).toProjection.QuotientCC (height 2) ∧ (t.move (ranked P V).toProjection).Done 0 := by
  obtain ⟨T⟩ := traces (P := P) (V := V)
  have pool := h.scope.pool 1 (by omega)
  have cc := T.quotient pool
  have f := fuses (V := V) h.scope.lists (h.scope.collect 0 (by omega))
  have s := h.scope.advance (i := 0) le_rfl f cc onto (density sz h.scope.density)
  refine ⟨cc,h.extend cc s (fun b => (h.trees b).move f)
    (h.cc.lift (height_strict (Nat.lt_succ_self 0)) f)
    (fun l b => (h.previous l b).short_lift (Grove.read_lists f)) ?_⟩
  intro l b a n
  exact T.single pool (fun p d => h.unused l b p (Value.down _ d n))

abbrev Vertices := Index (height 1) × Index (height 2)
abbrev Data := Vertices × Mu

theorem data_size (m : ℕ) : #Data ≤ width (m+2) := by
  have bound (i : ℕ) (l : i ≤ m+2) : #(Index (height i)) ≤ width (m+2) :=
    (mk_ord_toType _).le.trans ((height_le i).trans (increasing.monotone l))
  exact Iteration.ListName.prod (infinite _)
    (Iteration.ListName.prod (infinite _) (bound 1 (by omega)) (bound 2 (by omega)))
    (mu_le.trans (increasing.monotone (by omega)))

open Fol bSet SmallName SmallName.Internal
open FiniteHeight.Values (Jech32 Jech615)
open scoped Flypitch bSet

theorem first (m : ℕ) (cb : Jech32) (mc : Jech615) (rule : Fact3Over) :
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P) (_ : Nonempty (Order P Data))
      (t : Rows m P), let r := t.move (ranked P Data).toProjection
      t.Done 0 ∧ r.Done 0 ∧ r.Decoded ∧
      (∃ (A : Type) (_ : Preorder A) (_ : Nonempty A) (π : Projection (Order P Data) A),
        Iterated (m+2) A ∧ Function.Surjective π.proj ∧
        π.QuotientCC (height (m+2)) ∧ KeepsOver π) ∧
      boolean_realize_sentence (_root_.V (Value (Order P Data))) (powerEq 0 1) = ⊤ ∧
      boolean_realize_sentence (_root_.V (Value (Order P Data))) (powerEq (m+1) (m+2)) = ⊤ := by
  obtain ⟨Q,ord,ne,r,h⟩ := Rows.descend cb mc (Nat.zero_le m)
  obtain ⟨x,_⟩ := onto (V := Data) (Classical.choice ne)
  have non : Nonempty (Order Q Data) := ⟨x⟩
  obtain ⟨_,z⟩ := split (data_size m) h
  have a := z.scope.levels
  exact ⟨Q,ord,ne,non,r,h,z,z.toLinked.decode a cb (fun i l => z.scope.points i (by omega)),
    z.scope.keeps rule,a.gch 0 (by omega) (z.scope.power 0 (by omega)),
    a.gch _ le_rfl z.scope.upper⟩

end Arrays

end Continuum.Preparation.Batch
end
