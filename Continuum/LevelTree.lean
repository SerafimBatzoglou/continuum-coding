module

public import Continuum.Table

/-! # Tree certificates with ordinal nodes, the three predicate bits and branch witnesses -/

@[expose] public section
namespace Continuum

structure LevelTree (ρ : Cardinal.{0}) where
  level : Index ρ → Set (Index ρ)
  pred : Index ρ → Index ρ → Prop
  onto : ∀ i, (level i).Nonempty
  disjoint : ∀ {i j u}, u ∈ level i → u ∈ level j → i = j
  typed : ∀ {u v}, pred u v → ∃ i j, u ∈ level i ∧ v ∈ level j ∧ i < j
  trans : ∀ {u v w}, pred u v → pred v w → pred u w
  previous : ∀ {i j v}, i < j → v ∈ level j → ∃! u, u ∈ level i ∧ pred u v
  linear : ∀ {u v w}, pred u w → pred v w → pred u v ∨ u = v ∨ pred v u

namespace LevelTree
variable {ρ : Cardinal.{0}} (T : LevelTree ρ)

def node (u : Index ρ) : Prop := ∃ i, u ∈ T.level i

theorem increasing {u v i j : Index ρ} (hu : u ∈ T.level i) (hv : v ∈ T.level j)
    (p : T.pred u v) : i < j := by
  obtain ⟨a,b,ha,hb,h⟩ := T.typed p
  rwa [T.disjoint hu ha,T.disjoint hv hb]

theorem irrefl (u : Index ρ) : ¬ T.pred u u := by
  intro p
  obtain ⟨i,_,hi,_⟩ := T.typed p
  exact (lt_irrefl i) (T.increasing hi hi p)

theorem compare {u v w i j : Index ρ} (hu : u ∈ T.level i) (hv : v ∈ T.level j)
    (a : T.pred u w) (b : T.pred v w) (lt : i < j) : T.pred u v := by
  rcases T.linear a b with h|rfl|h
  · exact h
  · exact (lt.ne (T.disjoint hu hv)).elim
  · exact (lt.asymm (T.increasing hv hu h)).elim

def Branch (f : Index ρ → Index ρ) : Prop :=
  (∀ i, f i ∈ T.level i) ∧ ∀ ⦃i j⦄, i < j → T.pred (f i) (f j)

def HasBranch : Prop := ∃ f, T.Branch f

/-- Each predicate is total on both ordinal coordinates. -/
noncomputable def bit (k : Fin 3) (u v : Index ρ) : Bool := by
  classical
  exact if k = 0 then decide (T.node u ∧ Index.rank v = 0)
    else if k = 1 then decide (T.pred u v) else decide (u ∈ T.level v)

@[simp] theorem bit_zero (u v : Index ρ) :
    T.bit 0 u v = true ↔ T.node u ∧ Index.rank v = 0 := by simp [bit]

@[simp] theorem bit_one (u v : Index ρ) :
    T.bit 1 u v = true ↔ T.pred u v := by simp [bit]

@[simp] theorem bit_two (u v : Index ρ) :
    T.bit 2 u v = true ↔ u ∈ T.level v := by simp [bit]

theorem ext {S T : LevelTree ρ} (e : ∀ k u v, S.bit k u v = T.bit k u v) : S = T := by
  have lev : S.level = T.level := by
    funext i
    exact Set.ext fun u => by rw [← S.bit_two,← T.bit_two,e]
  have ord : S.pred = T.pred := by
    funext u v
    exact propext (by rw [← S.bit_one,← T.bit_one,e])
  cases S
  cases T
  congr

end LevelTree
end Continuum
