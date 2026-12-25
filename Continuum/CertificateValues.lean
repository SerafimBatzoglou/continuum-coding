module

public import Continuum.PredicateValues

/-! # Evaluation of the complete nested graph, including named certificates -/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Tower.Eval
open Cardinal Value Iteration.Final StationaryName BooleanTest

variable {P : Type} [Preorder P] {p : P} {n m : ℕ}

def cert (W : Cells m P) : (t i : ℕ) → i + t = m → Index m → Value P
  | 0, _, _, j => ask (i := m) fun k u v => hit W (predicate m (j,k,u,v))
  | t+1, i, e, j => ask (i := i) fun k u v b =>
    cert W t (i+1) (by omega) (between (show i ≤ m by omega) (j,k,u,v,b))

theorem stable (ccc : CCC P) {i : ℕ} (h : 1 < i) (T : Tree i) :
    branchValue P T = Value.const _ T.HasBranch := by
  have lt : ℵ₁ < base i := Syntax.first_eq ▸ strict h
  have reg : RegularHeight (base i) := by
    cases i with
    | zero => omega
    | succ j => exact regular _
  apply Value.ext
  intro q
  constructor
  · intro m
    obtain ⟨_,_,⟨a⟩⟩ := m q le_rfl
    exact a.ground_branch ccc reg lt
  · exact fun a r _ => ⟨r,le_rfl,⟨BranchDecisions.of_ground r a⟩⟩

variable {W : Tab (n+1)} {F : Family (n+1)} {Z : Cells (n+1) P}

def UpperFixed (P : Type) [Preorder P] (F : Family (n+1)) :=
  ∀ i (l : 1 < i) (h : i ≤ n+1) j, branchValue P (F i l.le h j) =
    Value.const _ (F i l.le h j).HasBranch

theorem cert_iff (meet : MeetsGround P) (upper : UpperFixed P F) (c : Correct W F) (z : Matches p Z W)
    (t i : ℕ) (l : 1 ≤ i) (e : i + t = n+1) (j : Index (n+1)) :
    Same p (cert Z t i e j) (branchValue P (F i l (by omega) j)) := by
  induction t generalizing i j with
  | zero =>
    simp only [Nat.add_zero] at e
    subst i
    rw [cert]
    apply ask_iff
    intro k u v b
    rw [bit_literal]
    exact hit_iff meet (regular n) z _ (c.upper j k u v) b
  | succ t ih =>
    rw [cert]
    apply ask_iff
    intro k u v b
    have h : i < n+1 := by omega
    have g := ih (i+1) (by omega) (by omega) (between h.le (j,k,u,v,b))
    rw [upper _ (by omega),c.nextLevel i l h j k u v b] at g
    rw [bit_literal]
    exact g

def sides (Z : Cells (n+1) P) (j : Index (n+1)) (Y : Points (n+1) → Value P)
    (d : Value P) : Value P :=
  ⨅ η, reads (row Y d η) fun b => cert Z n 1 (Nat.add_comm ..) (bottom (n+1) (j,η,b))

def graph (P : Type) [Preorder P] (j : Index (n+1)) (Y : Points (n+1) → Value P)
    (d : Value P) : Value P :=
  close fun p => ∃ y, (selectKey y).atCond p ∧ ∃ Z, supply y n Z p ∧ (sides Z j Y d).atCond p

def asBottom (F : Family (n+1)) : Bottom (n+1) :=
  fun j => Eq.mp (congrArg LevelTree Syntax.first_eq) (F 1 le_rfl (by omega) j)

theorem branch_cast {κ ν : Cardinal.{0}} (e : κ = ν) (T : LevelTree κ) :
    branchValue P (Eq.mp (congrArg LevelTree e) T) = branchValue P T := by
  subst ν
  rfl

theorem branch_bottom (F : Family (n+1)) (j : Index (n+1)) :
    branchValue P (asBottom F j) = branchValue P (F 1 le_rfl (by omega) j) :=
  branch_cast Syntax.first_eq _

theorem sides_iff (meet : MeetsGround P) (upper : UpperFixed P F) (c : Correct W F) (z : Matches p Z W)
    (j : Index (n+1)) (Y : Points (n+1) → Value P) (d : Value P) :
    (sides Z j Y d).atCond p ↔ (selectRow (asBottom F) j Y d).atCond p := by
  simp only [sides,selectRow,all_at,branch_bottom]
  refine forall_congr' fun η => ?_
  rw [reads,reads,some_at,some_at]
  have eq (b : Bool) := cert_iff meet upper c z n 1 le_rfl (Nat.add_comm ..) (bottom _ (j,η,b))
  constructor
  · intro m q l
    obtain ⟨r,k,b,u,v⟩ := m q l
    exact ⟨r,k,b,u,(eq b r (k.trans l)).mp v⟩
  · intro m q l
    obtain ⟨r,k,b,u,v⟩ := m q l
    exact ⟨r,k,b,u,(eq b r (k.trans l)).mpr v⟩


/-- Compute the complete graph, allowing arbitrary names for every
table, every requested triple of predicates and the branches. -/
theorem graph_eq_of_upper (meet : MeetsGround P) (upper : UpperFixed P F) {a : Set (Points 1)}
    (key : ∀ (y : Points 1 → Value P) p, (selectKey y).atCond p ↔
      ∀ l, Same p (y l) (Value.const _ (l ∈ a)))
    (s : Supply a n W) (c : Correct W F) (j : Index (n+1)) (Y : Points (n+1) → Value P)
    (d : Value P) : graph P j Y d = selectRow (asBottom F) j Y d := by
  apply Value.ext
  intro p
  constructor
  · intro h
    apply Value.regular
    intro q l
    obtain ⟨r,k,y,u,Z,b,m⟩ := h q l
    have z := (supply_iff meet ((key y r).mp u) s Z).mp b
    exact ⟨r,k,(sides_iff meet upper c z j Y d).mp m⟩
  · intro h q l
    let y := fun j => Value.const P (j ∈ a)
    have eq : ∀ j, Same q (y j) (Value.const P (j ∈ a)) := fun _ _ _ => Iff.rfl
    exact ⟨q,le_rfl,y,(key y q).mpr eq,checkTab W,
      (supply_iff meet eq s _).mpr (checked q W),
      (sides_iff meet upper c (checked q W) j Y d).mpr (Value.down _ l h)⟩


theorem graph_eq (club : Jech113a) (ccc : CCC P) {a : Set (Points 1)}
    (key : ∀ (y : Points 1 → Value P) p, (selectKey y).atCond p ↔
      ∀ l, Same p (y l) (Value.const _ (l ∈ a)))
    (s : Supply a n W) (c : Correct W F) (j : Index (n+1)) (Y : Points (n+1) → Value P)
    (d : Value P) : graph P j Y d = selectRow (asBottom F) j Y d :=
  graph_eq_of_upper (meets_ccc club ccc) (fun _ l _ _ => stable ccc l _) key s c j Y d

end Continuum.FiniteHeight.Tower.Eval
end
