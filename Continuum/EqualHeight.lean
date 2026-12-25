import Continuum.ArrayTraces

/-! # Preserving every older decision at the first and all higher branch heights -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
open BooleanTest.Game (left_at right_at pick_at)
variable {θ τ ρ : Cardinal.{0}} {P V I X Y : Type} [Preorder P]
  {p q r : P} {s : X → Set V} {idx : X → Index ρ} {W : X → P → Prop} {root : Set V}
variable {R : Type} [Preorder R] {π : Projection R P} {a : R}
open Grove (Node Levels SingleCC Agree branchAt moveTree agree_iff)
variable {B : Levels P θ ρ}

theorem Grove.Exact.move_unused {v : Value P} (e : Grove.Exact B v)
    (tr : Grove.Tree (moveTree π B)) (inf : ℵ₀ ≤ θ) (reg : RegularHeight ρ)
    (cc : ∀ a, vᶜ.atCond (π.proj a) → SingleCC (moveTree π B) a) :
    Grove.Exact (moveTree π B) (pull π v) := by
  intro a
  constructor
  · rintro ⟨X,m⟩
    change v.atCond (π.proj a)
    apply Value.regular
    intro p l
    obtain ⟨q,d,h|h⟩ := v.casesAt p
    · exact ⟨q,d,h⟩
    obtain ⟨y,k,z⟩ := π.lift _ _ (d.trans l)
    exact ((cc y (Value.down _ z h)).no_path tr inf reg
      (x := X) (fun i => (m i).down k)).elim
  intro h
  obtain ⟨y,m⟩ := (e _).mpr h
  exact ⟨Grove.project π y,fun i => Grove.through_iff.mpr (m i)⟩

namespace Rows
variable {m : ℕ} [Nonempty P] [Nonempty R] {t : Rows m P}

theorem Done.extend (h : Done t 0)
    (cc : π.QuotientCC (height 2)) (s : Scope R m 1)
    (bot : ∀ b, Grove.Tree (moveTree π (t.B 0 b)))
    (prod : Grove.ProductCC (fun b => moveTree π (t.B 0 b)))
    (up : 0 < m → ∀ b, Grove.Tree (moveTree π (t.B 1 b)))
    (sp : ∀ (l : 0 < m) b a, (chosen l.le (t.B 0) b)ᶜ.atCond (π.proj a) →
      SingleCC (moveTree π (t.B 1 b)) a) : Done (t.move π) 0 := by
  refine ⟨⟨⟨?_,?_,?_,?_⟩,bot,prod⟩,s,up,?_⟩
  · simp only [Rows.move,topBits_pull]
    exact h.top.lift π
  · intro j l d
    simp only [Rows.move,lowerBits_pull]
    exact (h.tables j l d).lift π
  · intro j l d b p
    exact Grove.Proper.move π (h.proper j l d b _)
  · intro j l d b a u v x
    simp only [Rows.move,Grove.bits_project,← Table.pull_lit]
    have old := h.exact j l d b a u v x
    cases j with
    | zero =>
      apply old.move_unused (up d _) (height_reg 0).unct.le (height_reg 1)
      intro r z
      apply sp d
      rwa [chosen_at]
    | succ j =>
      exact old.move (h.scope.pool 1 (by omega)) cc (height_reg (j+2))
        (height_strict (by omega)) (h.scope.points (j+2) (by omega)) (h.scope.points 1 (by omega))
  intro l b a n
  simp only [Rows.move,chosen_pull,← pull_neg] at n
  exact sp l b a n

end Rows

end Continuum.Preparation.Batch
end
