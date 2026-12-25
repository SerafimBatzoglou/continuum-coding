module

public import Continuum.TowerMaps

/-! # The typed graph with nested table witnesses and positive branch requests -/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Tower
open Cardinal

variable {m i : ℕ}

abbrev Tab (i) := Table (base i)
abbrev Tree (i) := LevelTree (base i)

def Encodes (a : Set (Points 1)) (P : Tab 1) :=
  ∀ u v s, P u v = some s ↔ triple 1 (u,v,s) ∈ a

def Step (P : Tab i) (Q : Tab (i+1)) :=
  ∀ u v s, P.Read (cell i (u,v,s)) (decide (Q u v = some s))

/-- Supply a sequence of tables ending in Q. The predecessor at each
step is chosen before testing any of the cells of its successor. -/
def Supply (a : Set (Points 1)) : (n : ℕ) → Tab (n+1) → Prop
  | 0, Q => Encodes a Q
  | n+1, Q => ∃ P, Supply a n P ∧ Step P Q

def Upper (P : Tab m) (j : Index m) (T : Tree m) :=
  ∀ k u v, P.Read (predicate m (j,k,u,v)) (T.bit k u v)

/-- A request always uses the same top table. The parameter t counts
the strict increases of tree height still needed to reach the top. -/
def Cert (P : Tab m) : (t i : ℕ) → i + t = m → Index m → Prop
  | 0, _, _, j => ∃ U, Upper P j U ∧ U.HasBranch
  | t+1, i, e, j =>
    ∃ T : Tree i, (∀ k u v,
      Cert P t (i+1) (by omega) (between (show i ≤ m by omega) (j,k,u,v,T.bit k u v))) ∧
      T.HasBranch

open scoped Classical in
def digit {X : Type} (s : Set X) (x : X) : Bool := decide (x ∈ s)

theorem digit_iff {X : Type} (s : Set X) (x : X) : digit s x = true ↔ x ∈ s := by
  classical
  exact decide_eq_true_iff

def Selector (E : Points 1 → Prop) (a : Set (Points 1)) :=
  ∀ l, E (tag (l,digit a l))

def string (x : Set (Points m)) (d : Bool) : Option (Points m) → Bool
  | some i => digit x i
  | none => d

variable {n : ℕ}

def Sides (P : Tab (n+1)) (b : Index (n+1)) (x : Set (Points (n+1))) (d : Bool) :=
  ∀ η, Cert P n 1 (Nat.add_comm ..) (bottom (n+1) (b,η,string x d η))

def Graph (E : Points 1 → Prop) (b : Index (n+1)) (x : Set (Points (n+1))) (d : Bool) :=
  ∃ a, Selector E a ∧ ∃ P, Supply a n P ∧ Sides P b x d

theorem regular (i : ℕ) : RegularHeight (base (i+1)) := by
  rw [← succ]
  exact ⟨isRegular_succ (inf i),(inf i).trans_lt (Order.lt_succ _)⟩

theorem Selector.unique {E : Points 1 → Prop} {a s : Set (Points 1)}
    (exactE : ∀ j, E j ↔ ∃ l, tag (l,digit a l) = j) (h : Selector E s) : s = a := by
  ext l
  obtain ⟨i,e⟩ := (exactE _).mp (h l)
  have eq := tag.injective e
  have il : i = l := congrArg Prod.fst eq
  subst i
  rw [← digit_iff,← digit_iff a,show digit a l = digit s l from congrArg Prod.snd eq]

theorem option_ext {a b : Option Bool} (e : ∀ s, a = some s ↔ b = some s) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some s => exact (e s).mpr rfl
  | some s => exact ((e s).mp rfl).symm

theorem Supply.unique {a : Set (Points 1)} {P Q : Tab (n+1)}
    (h : Supply a n P) (g : Supply a n Q) : P = Q := by
  induction n with
  | zero =>
    rw [Supply] at h g
    exact funext fun u => funext fun v => option_ext fun s => (h u v s).trans (g u v s).symm
  | succ n ih =>
    rw [Supply] at h g
    obtain ⟨A,h,p⟩ := h
    obtain ⟨B,g,q⟩ := g
    obtain rfl := ih h g
    funext u v
    apply option_ext
    intro s
    have e := (p u v s).unique (regular n) (q u v s)
    exact decide_eq_true_iff.symm.trans (by rw [e,decide_eq_true_iff])

theorem Upper.unique {P : Tab (n+1)} {j : Index (n+1)} {S T : Tree (n+1)}
    (h : Upper P j S) (g : Upper P j T) : S = T :=
  LevelTree.ext fun k u v => (h k u v).unique (regular n) (g k u v)

end Continuum.FiniteHeight.Tower
end
