module

public import Continuum.LowerRow
public import Continuum.Rich

/-! # The last row, splitting, and the output clauses -/

@[expose] public section
noncomputable section
namespace Continuum.Preparation
open Cardinal Set LevelTree FiniteHeight Iteration

variable {P : Type} [Preorder P] {m : ℕ}

theorem ArithmeticAt.ch (h : ArithmeticAt m 1) : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁ := by
  simpa [base] using h.low 0 zero_lt_one

theorem Prepared.bottom (h : Prepared (m+1) 0) (height : 2 ≤ m+1) :
    (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁ ∧ 2 ^ base (m+1) = base (m+1+1) ∧
    Tower.Supply h.data.key m (h.data.tab (m+1) h.data.le le_rfl) ∧
    Tower.Correct (h.data.tab (m+1) h.data.le le_rfl) h.data.family ∧
    h.data.Extra height ∧ FamilyAt ℵ₀ h.data.inventory.first := by
  exact ⟨h.arith.ch,h.arith.high,h.data.supply,h.data.correct,h.unused height,
    by simpa only [base0] using h.current⟩

def Split (m : ℕ) (P : Type) [Preorder P] :=
  Powers (m+1) 1 P ∧ ∃ D : Inventory (m+1) 1,
    D.Retained P ∧ FamilyLaw (base 0) P D.first ∧
    ∃ x : A.ArrayName (requested (Tower.key D.table)) P, x.Rich

theorem split (rules : Fact3) (height : 2 ≤ m+1) (h : Prepared (m+1) 0) :
    Safe (m+1) 1 (A.SplitOrder (requested h.data.key)) ∧
      Split m (A.SplitOrder (requested h.data.key)) := by
  obtain ⟨ch,pow,_,_,e,_⟩ := h.bottom height
  let B := requested h.data.key
  have k := (first_step height B ch pow).toKeeps
  have s := k.safe rules
  exact ⟨s,s.toPowers,_,h.data.split_retained height e ch B,k.current h.current,
    _,A.ArrayName.rich B ch⟩

def Obstruction (P : Type) [Preorder P] :=
  ∃ L, #(Q L) ≤ ℵ_ 2 ∧ Limits.Knaster (Q L) ∧ PreservesCC ℵ₁ P (Q L) ∧
    #Limits.Task ≤ ℵ_ 2 ∧ (∀ t a, ∃ b ≤ a, b ∈ Limits.demand L t) ∧
    ∀ p : P, ∀ F, ¬ Limits.MeetsAt p (Limits.demand L) F

def OutputAt (m : ℕ) (P : Type) [Preorder P] :=
  Final.Clauses m P ∧ Obstruction P

structure Preserving (P : Type) [Preorder P] : Prop where
  nonempty : Nonempty P
  cards : Uncollapsed P
  large : Large.Inamdar23 → Large.Inamdar29 → ∀ δ, Large.Supercompact δ → Large.Survives δ P

theorem Safe.preserves {i : ℕ} (h : Safe m i P) : Preserving P :=
  ⟨h.nonempty,h.cards,h.large⟩

theorem output (rules : Fact3) (club : StationaryName.Jech113a)
    (height : 2 ≤ m+1) (h : Split m Unit) :
    ∃ (P : Type) (_ : Preorder P), Preserving P ∧ CCC P ∧ OutputAt m P := by
  obtain ⟨a,D,r,F,x,hx⟩ := h
  let S := r.read le_rfl
  have f : FamilyAt ℵ₀ D.first := by simpa only [base0] using F.read (Tower.regular 0)
  obtain ⟨_,D,cc,c,clauses,large,obs⟩ := final_step rules height S club a.read.ch a.read.high
    f.independent f.normal hx.law
  exact ⟨D.Cond,_,⟨inferInstance,c,fun g t δ d => (large g t δ d).2⟩,cc,clauses,obs⟩

end Continuum.Preparation
end
