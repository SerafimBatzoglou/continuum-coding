import Continuum.BranchSets

/-! # The set assertions carried along the finite descent -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Semantics
open Cardinal Set Value SmallName SmallName.Internal LevelTree
open BooleanTest.Game (pick_at)
open BooleanTest.Truth (join)
open FiniteHeight (base Points)
open FiniteHeight.Tower (Row Tab Tree regular choices)
open FiniteHeight.Tower.Eval (Cells checkTab)
variable {P : Type} [Preorder P] [Nonempty P] {p : P}
    {κ θ ρ : Cardinal.{0}} {m i : ℕ} {I R : Type}

open FiniteHeight.Tower

omit [Nonempty P] in
theorem forall_top {α : Sort*} (f : α → Value P) :
    (⨅ i, f i) = ⊤ ↔ ∀ i, f i = ⊤ := by
  simp only [← top_le_iff,le_iInf_iff]

theorem const_top (s : Prop) : Value.const P s = ⊤ ↔ s :=
  ⟨fun h => by
    obtain ⟨p⟩ := ‹Nonempty P›
    change (Value.const P s).atCond p
    rw [h]; trivial,fun h => top_unique fun _ _ => h⟩

theorem join_top {α : Type*} (f : α → Value Unit) :
    (⨆ i, f i) = ⊤ ↔ ∃ i, f i = ⊤ := by
  constructor
  · intro h
    have t : (⨆ i, f i).atCond () := by rw [h]; trivial
    obtain ⟨_,_,i,b⟩ := (some_at ..).mp t () le_rfl
    exact ⟨i,top_unique fun _ _ => b⟩
  · rintro ⟨i,e⟩
    exact top_unique (le_iSup_of_le i e.ge)

def powersBelow (P : Type) [Preorder P] [Nonempty P] (i : ℕ) :=
  ⨅ j, ⨅ _ : j < i, upperBound P (base j) (base (j+1))

def powers (P : Type) [Preorder P] [Nonempty P] (m i : ℕ) :=
  powersBelow P i ⊓ upperBound P (base m) (base (m+1))

theorem powers_iff : powers P m i = ⊤ ↔ Powers m i P := by
  simp only [powers,powersBelow,inf_eq_top_iff,forall_top,power_lists]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.low,h.high⟩⟩

theorem checked_visit (W : Tab i) (a : Table.Address (base i)) (b : Bool) :
    Full.visit (P := P) (checkTab W) a b = ⊤ ↔ Reading P W a b := by
  rw [Full.visit_eq]
  exact ⟨fun h p => by rw [h]; trivial, fun h => top_unique fun p _ => h p⟩

def newTable (P : Type) [Preorder P] [Nonempty P]
    (d : Table.Address (base (i+1)) → Bool) :=
  Full.allCells P (i+1) fun Z => Full.table Z ⊓ ⨅ b, Full.visit Z b (d b)

theorem table_forces {d : Table.Address (base (i+1)) → Bool} {Z : Cells (i+1) P}
    (a : TableAt d Z) : newTable P d = ⊤ := by
  rw [newTable,Full.allCells,Coordinates.ternary_eq]
  apply top_unique
  apply le_iSup_of_le Z
  rw [top_le_iff,inf_eq_top_iff,forall_top]
  exact ⟨top_unique fun p _ => (Full.table_iff _).mpr (a.functional p),
    fun b => (Full.visit_eq ..).trans (a.readings b)⟩

theorem table_read {d : Table.Address (base (i+1)) → Bool}
    (h : newTable Unit d = ⊤) : ∃ Z, TableAt (P := Unit) d Z := by
  rw [newTable,Full.allCells,Coordinates.ternary_eq,join_top] at h
  obtain ⟨Z,z⟩ := h
  rw [inf_eq_top_iff,forall_top] at z
  exact ⟨Z,fun p => (Full.table_iff _).mp (by rw [z.1]; trivial),
    fun b => (Full.visit_eq ..).symm.trans (z.2 b)⟩

def retained (P : Type) [Preorder P] [Nonempty P] (D : Inventory m i) :=
  Value.const P (∀ j l r b, (D.trees j l r b).Splitting) ⊓
  ((⨅ b, ⨅ k, ⨅ u, ⨅ v, Full.visit (P := P) (checkTab (D.tab m D.le le_rfl))
      (predicate m (b,k,u,v)) ((D.trees m D.le le_rfl b).bit k u v)) ⊓
   ((⨅ j, ⨅ l : i ≤ j, ⨅ r : j < m, ⨅ u, ⨅ v, ⨅ s,
      Full.visit (P := P) (checkTab (D.tab j l r.le)) (cell j (u,v,s))
        (decide (D.tab (j+1) (by omega) r u v = some s))) ⊓
    (⨅ j, ⨅ l : i ≤ j, ⨅ r : j < m, ⨅ b,
      iffValue (path P (D.trees (j+1) (by omega) r b)) (b ∈ choices r.le (D.trees j l r.le)))))

theorem retained_iff (D : Inventory m i) : retained P D = ⊤ ↔ D.Retained P := by
  simp only [retained,inf_eq_top_iff,forall_top,const_top,checked_visit,iffValue_iff,path_iff]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.split,h.top,h.step,h.pattern⟩⟩

def selection (P : Type) [Preorder P] [Nonempty P] (D : Inventory m (i+1+1))
    (T : Row m (i+1)) :=
  let S := choices (Nat.le_of_succ_le D.le) T
  (⨅ b, iffValue (path P (D.first b)) (b ∈ S)) ⊓
    (⨅ b, ⨅ _ : b ∉ S, chain (base (i+1+1)) P (D.first b).Node)

theorem selection_iff (D : Inventory m (i+1+1)) (T : Row m (i+1)) :
    selection P D T = ⊤ ↔ SelectionAt D T P := by
  simp only [selection,inf_eq_top_iff,forall_top,iffValue_iff,path_iff,chain_iff]
  exact ⟨fun h => ⟨fun p b => h.1 b p,h.2⟩,fun h => ⟨fun b p => h.pattern p b,h.unused⟩⟩


end Continuum.Preparation.Semantics
end
