module

public import Continuum.Tower

/-! # Exact decoding of every subset and its stationarity bit at every finite height -/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Tower
open Cardinal

variable {m i : ℕ}

abbrev Family (m) := ∀ (i : ℕ), 1 ≤ i → i ≤ m → Index m → Tree i

variable {n : ℕ}

structure Correct (P : Tab (n+1)) (F : Family (n+1)) : Prop where
  upper : ∀ j, Upper P j (F (n+1) (by omega) le_rfl j)
  nextLevel : ∀ i (l : 1 ≤ i) (h : i < n+1) j k u v e,
    (F (i+1) (by omega) h (between h.le (j,k,u,v,e))).HasBranch ↔
      (F i l h.le j).bit k u v = e

variable {P : Tab (n+1)} {F : Family (n+1)}

theorem Correct.cert_iff (c : Correct P F) (t i : ℕ) (l : 1 ≤ i)
    (e : i + t = n+1) (j : Index (n+1)) :
    Cert P t i e j ↔ (F i l (by omega) j).HasBranch := by
  induction t generalizing i j with
  | zero =>
    simp only [Nat.add_zero] at e
    subst i
    rw [Cert]
    constructor
    · rintro ⟨T,h,b⟩
      rwa [h.unique (c.upper _)] at b
    · exact fun b => ⟨_,c.upper j,b⟩
  | succ t ih =>
    have h : i < n+1 := by omega
    have step k u v d :
        Cert P t (i+1) (by omega) (between h.le (j,k,u,v,d)) ↔
          (F i l h.le j).bit k u v = d :=
      (ih (i+1) (by omega) (by omega) _).trans (c.nextLevel i l h j k u v d)
    rw [Cert]
    constructor
    · rintro ⟨T,r,b⟩
      have eq : F i l h.le j = T :=
        LevelTree.ext fun k u v => (step k u v _).mp (r k u v)
      rwa [← eq] at b
    · exact fun b => ⟨_,fun k u v => (step k u v _).mpr rfl,b⟩

def BottomRule (F : Family (n+1)) (b : Index (n+1)) (x : Set (Points (n+1))) (d : Bool) :=
  ∀ η s, (F 1 le_rfl (by omega) (bottom (n+1) (b,η,s))).HasBranch ↔ string x d η = s

theorem Correct.sides_iff (c : Correct P F) {b : Index (n+1)} {x : Set (Points (n+1))}
    {d : Bool} (bot : BottomRule F b x d) (y : Set (Points (n+1))) (s : Bool) :
    Sides P b y s ↔ y = x ∧ s = d := by
  have step (η u) : Cert P n 1 (Nat.add_comm ..) (bottom (n+1) (b,η,u)) ↔
      string x d η = u := (c.cert_iff _ _ le_rfl _ _).trans (bot η u)
  constructor
  · intro h
    have eq η := (step η _).mp (h η)
    refine ⟨?_,(eq none).symm⟩
    ext i
    have e : digit x i = digit y i := eq (some i)
    rw [← digit_iff,← digit_iff x,e]
  · rintro ⟨rfl,rfl⟩ η
    exact (step η _).mpr rfl

/-- Only the branch rule at the queried index is needed. -/
theorem decoding {E : Points 1 → Prop} {a : Set (Points 1)}
    (exactE : ∀ j, E j ↔ ∃ l, tag (l,digit a l) = j)
    (tables : Supply a n P) (c : Correct P F) {b : Index (n+1)}
    {x : Set (Points (n+1))} {d : Bool} (bot : BottomRule F b x d)
    (y : Set (Points (n+1))) (s : Bool) :
    Graph E b y s ↔ y = x ∧ s = d := by
  constructor
  · rintro ⟨a',sel,Q,h,g⟩
    obtain rfl := sel.unique exactE
    obtain rfl := h.unique tables
    exact (c.sides_iff bot y s).mp g
  · intro e
    exact ⟨a,fun l => (exactE _).mpr ⟨l,rfl⟩,P,tables,(c.sides_iff bot y s).mpr e⟩

end Continuum.FiniteHeight.Tower
end
