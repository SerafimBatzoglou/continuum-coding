module

public import Continuum.TowerDecode
public import Continuum.TableNames
public import Continuum.BranchSelection

/-! # The three prescriptions and the final key of §9 -/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Tower
open Cardinal Set LevelTree

variable {m i : ℕ}

abbrev Row (m i) := Index m → Tree i

def topBits (T : Row m m) : Table.Address (base m) → Bool :=
  Function.extend (predicate m) (fun v => (T v.1).bit v.2.1 v.2.2.1 v.2.2.2) (fun _ => false)

def lowerBits (Q : Tab (i+1)) : Table.Address (base i) → Bool :=
  Function.extend (cell i) (fun v => decide (Q v.1 v.2.1 = some v.2.2)) (fun _ => false)

def choices (h : i ≤ m) (T : Row m i) : Set (Index m) :=
  range fun v : Index m × Fin 3 × Points i × Points i =>
    between h (v.1,v.2.1,v.2.2.1,v.2.2.2,(T v.1).bit v.2.1 v.2.2.1 v.2.2.2)

theorem choose_iff (h : i ≤ m) (T : Row m i) (j k u v e) :
    between h (j,k,u,v,e) ∈ choices h T ↔ (T j).bit k u v = e := by
  constructor
  · rintro ⟨⟨a,b,x,y⟩,eq⟩
    have hh := (between h).injective eq
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl,rfl,rfl,rfl,bit⟩ := hh
    exact bit
  · intro eq
    exact ⟨(j,k,u,v),congrArg (fun e => between h (j,k,u,v,e)) eq⟩

def key (P : Tab 1) : Set (Points 1) :=
  triple 1 '' {v | P v.1 v.2.1 = some v.2.2}

theorem key_encodes (P : Tab 1) : Encodes (key P) P := by
  intro u v s
  constructor
  · exact fun h => ⟨(u,v,s),h,rfl⟩
  · rintro ⟨x,h,e⟩
    obtain rfl := (triple 1).injective e
    exact h

theorem upper_of_reads (T : Row m m) {P : Tab m}
    (reads : ∀ b, P.Read b (topBits T b)) (j) : Upper P j (T j) := by
  intro k u v
  have e : topBits T (predicate m (j,k,u,v)) = (T j).bit k u v :=
    (predicate m).injective.extend_apply _ _ _
  rw [← e]
  exact reads _

theorem step_of_reads (Q : Tab (i+1)) {P : Tab i}
    (reads : ∀ b, P.Read b (lowerBits Q b)) : Step P Q := by
  intro u v s
  have e : lowerBits Q (cell i (u,v,s)) = decide (Q u v = some s) :=
    (cell i).injective.extend_apply _ _ _
  rw [← e]
  exact reads _

theorem between_selection (h : i < m) (T : Row m i) {U : Row m (i+1)}
    (F : FamilyAt (base i) U) (reg : (base i).IsRegular)
    (pow : ∀ κ < base i, base i ^ κ ≤ base i)
    (p : Product (base i) U (choices h.le T)) (j k u v e) :
    Nonempty (BranchDecisions (U (between h.le (j,k,u,v,e))) p) ↔
      (T j).bit k u v = e :=
  (Product.branch_iff reg pow (succ i) F p _).trans (choose_iff _ _ _ _ _ _ _)

theorem other_side (h : i < m) (T : Row m i) {U : Row m (i+1)}
    (F : FamilyAt (base i) U) (reg : (base i).IsRegular)
    (pow : ∀ κ < base i, base i ^ κ ≤ base i) (j k u v e) (wrong : (T j).bit k u v ≠ e) :
    PreservesCC (base (i+1)) (Product (base i) U (choices h.le T))
      (U (between h.le (j,k,u,v,e))).Node :=
  (Product.selection reg pow (succ i) F _).2.2.2.1 _ (mt (choose_iff _ _ _ _ _ _ _).mp wrong)

end Continuum.FiniteHeight.Tower
end
