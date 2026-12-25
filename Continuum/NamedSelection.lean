import Continuum.SelectedPaths

/-! # The side chosen by each lower tree predicate and the next certificate -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points)
variable {i m : ℕ} {θ : Cardinal.{0}} {P R I S : Type} [Preorder P] [Preorder R] [Preorder S]
    {A : Arithmetic θ (base i)} {Z : I → Stem (base i) → Value P}
    {p : P} {N : Stem (base i) → Value P} {π : Projection R P} {C : I → Value R}

open FiniteHeight.Tower (between)

def selection (l : i ≤ m) (A : Arithmetic θ (base i)) (T : Stems m i P) :
    FiniteHeight.Index m → Value P :=
  Function.extend (between l)
    (fun z => lit (relation A (T z.1) z.2.1 z.2.2.1 z.2.2.2.1) z.2.2.2.2) (fun _ => ⊥)

theorem side (l : i ≤ m) (A : Arithmetic θ (base i)) (T : Stems m i P) (j k u v b) :
    selection l A T (between l (j,k,u,v,b)) = lit (relation A (T j) k u v) b :=
  (between l).injective.extend_apply _ _ _

theorem selection_lift (l : i ≤ m) (A : Arithmetic θ (base i)) (T : Stems m i P)
    (π : Projection R P) :
    selection l A (pullTrees π T) = fun j => pull π (selection l A T j) := by
  funext j
  by_cases h : ∃ t, between l t = j
  · obtain ⟨⟨k,c,u,v,b⟩,rfl⟩ := h
    rw [side,side,Table.pull_lit,← relation_lift]
    rfl
  · simp only [selection,Function.extend_apply' _ _ _ h]
    exact Value.ext fun _ => Iff.rfl

theorem descend_cert {t : ℕ} (eq : i + (t+1) = m) {T : Stems m i P} {W : Cells m P}
    (trees : ∀ j, Displayed A (T j))
    (h : ∀ j, cert W t (i+1) (by omega) j = selection (by omega : i ≤ m) A T j)
    (j : FiniteHeight.Index m) :
    cert W (t+1) i eq j = pathValue (relation A (T j)) := by
  rw [cert]
  exact answer (trees j).proper fun k u v b => (h _).trans (side _ _ _ _ _ _ _ _)

namespace Descent
variable {β : Cardinal.{0}} (l : i+1 ≤ m) (B : Arithmetic β (base i))
    (X : Cells (i+1) P) (U : Stems m (i+1) P)

abbrev First (B : Arithmetic β (base i)) (X : Cells (i+1) P) (m : ℕ) :=
  Preselection.Order B (lowerName X) (FiniteHeight.Index m)

abbrev trees (B : Arithmetic β (base i)) (X : Cells (i+1) P) (m : ℕ) :=
  plantNames (Table.Step (lowerName X)) B (FiniteHeight.Index m)

abbrev Order (l : i+1 ≤ m) (B : Arithmetic β (base i)) (X : Cells (i+1) P)
    (U : Stems m (i+1) P) :=
  PickOrder (base i) (Preselection.prior B (lowerName X) (FiniteHeight.Index m))
    U (selection (Nat.le_of_succ_le l) B (trees B X m))

def prior : Projection (Order l B X U) P := PickOrder.prior

def first : Projection (Order l B X U) (First B X m) := PickOrder.previous

def current : Stems m i (Order l B X U) := pullTrees (first l B X U) (trees B X m)

def table : Cells i (Order l B X U) :=
  pullCells (first l B X U) (Preselection.current B X (FiniteHeight.Index m))

theorem written :
    Table.Decodes (table l B X U) (lowerName (pullCells (prior l B X U) X)) := by
  have h := (Preselection.decodes B X (FiniteHeight.Index m)).lift (first l B X U)
  rw [lower_lift]
  simp only [lower_lift] at h
  exact h

end Descent

end Continuum.Preparation
end
