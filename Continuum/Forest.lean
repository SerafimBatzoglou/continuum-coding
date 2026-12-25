module

public import Continuum.Hypergraph
public import Mathlib.Algebra.Group.Fin.Basic

/-!
# Cycles marking vertices of a forest (Section 2.2)

A simple directed traversal of a cycle in the decorated graph stays in one
fiber. No reflection of nonedges is assumed.
-/

@[expose] public section

namespace Continuum

namespace Cycle
open Fin.NatCast

variable {n m : ℕ} [NeZero n] [NeZero m]

theorem cover (p : Fin n → Prop) (h : ∃ i, p i)
    (step : ∀ i, p i → p (i + 1)) : ∀ i, p i := by
  obtain ⟨i, hi⟩ := h
  have iter (k : ℕ) : p (i + (k : Fin n)) := by
    induction k with
    | zero => simpa using hi
    | succ k hk => simpa only [Nat.cast_succ, ← add_assoc] using step _ hk
  intro j
  have e : (((j - i).val : ℕ) : Fin n) = j - i := by
    apply Fin.ext
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (Fin.isLt _)]
  simpa only [e, add_sub_cancel] using iter (j - i).val

theorem exit (p : Fin n → Prop) (h : ∃ i, p i) (k : ∃ i, ¬ p i) :
    ∃ i, p i ∧ ¬ p (i + 1) := by
  by_contra! he
  obtain ⟨i, hi⟩ := k
  exact hi (cover p h he i)

theorem no_return (hn : 3 ≤ n) (i : Fin n) : i + 1 + 1 ≠ i := by
  intro he
  have h : (2 : Fin n) = 0 := by
    apply add_left_cancel (a := i)
    rw [add_zero, ← one_add_one_eq_two, ← add_assoc]
    exact he
  have e := congrArg Fin.val h
  change Fin.val ((2 : ℕ) : Fin n) = Fin.val (0 : Fin n) at e
  rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at e
  omega

/-- An injective cycle map between two ordinary cycles uses every vertex. -/
theorem lengths (hn : 3 ≤ n) (f : Fin n → Fin m) (hf : Function.Injective f)
    (edges : ∀ i, f i + 1 = f (i + 1) ∨ f (i + 1) + 1 = f i) :
    n = m := by
  have surj : Function.Surjective f := by
    apply cover (fun j => ∃ i, f i = j) ⟨f 0, 0, rfl⟩
    rintro _ ⟨i, rfl⟩
    rcases edges i with h | h
    · exact ⟨i + 1, h.symm⟩
    have e := edges (i - 1)
    rw [sub_add_cancel] at e
    rcases e with he | he
    · have eq := hf (add_right_cancel (he.trans h.symm))
      apply False.elim
      apply no_return hn (i - 1)
      simpa only [sub_add_cancel] using eq.symm
    · exact ⟨i - 1, he.symm⟩
  simpa using Fintype.card_congr (Equiv.ofBijective f ⟨hf, surj⟩)

end Cycle

/-- Directed edges point from parent to child. -/
structure Forest (V : Type*) where
  level : V → ℕ
  bit : V → Bool
  child : V → V → Prop
  next_level : ∀ a b, child a b → level b = level a + 1
  parent : ∀ a b c, child a c → child b c → a = b

namespace Forest
variable {V : Type*} (F : Forest V)

def len (a : V) := 5 + 2 * F.level a + (F.bit a).toNat

theorem len_ge (a : V) : 5 ≤ F.len a := by unfold len; omega
instance (a : V) : NeZero (F.len a) := ⟨by have := F.len_ge a; omega⟩

abbrev Point := Σ a, Fin (F.len a)

def root (a : V) : F.Point := ⟨a, 0⟩

def step (x : F.Point) : F.Point := ⟨x.1, x.2 + 1⟩

def Adj : Graph F.Point := fun x y =>
  F.step x = y ∨ F.step y = x ∨
  (x = F.root x.1 ∧ y = F.root y.1 ∧ (F.child x.1 y.1 ∨ F.child y.1 x.1))

theorem symm {x y : F.Point} (h : F.Adj x y) : F.Adj y x := by
  unfold Adj at *
  tauto

theorem cross {x y : F.Point} (h : F.Adj x y) (ne : x.1 ≠ y.1) :
    x = F.root x.1 ∧ y = F.root y.1 ∧ (F.child x.1 y.1 ∨ F.child y.1 x.1) := by
  rcases h with he | he | e
  · have hf := congrArg Sigma.fst he
    exact (ne hf).elim
  · have hf := congrArg Sigma.fst he
    exact (ne hf.symm).elim
  · exact e

theorem down {x y : F.Point} (h : F.Adj x y) (ne : x.1 ≠ y.1)
    (hle : F.level y.1 ≤ F.level x.1) :
    x = F.root x.1 ∧ y = F.root y.1 ∧ F.child y.1 x.1 := by
  obtain ⟨hx, hy, h' | h'⟩ := F.cross h ne
  · have := F.next_level _ _ h'
    omega
  · exact ⟨hx, hy, h'⟩

theorem same {a : V} {i j : Fin (F.len a)} :
    F.Adj ⟨a, i⟩ ⟨a, j⟩ ↔ i + 1 = j ∨ j + 1 = i := by
  have he : ¬ F.child a a := by
    intro h
    have := F.next_level _ _ h
    omega
  simp [Adj, step, he]

theorem irreflexive (x : F.Point) : ¬ F.Adj x x := by
  obtain ⟨a, i⟩ := x
  rw [F.same, or_self]
  intro eq
  exact Cycle.no_return (le_trans (by decide : 3 ≤ 5) (F.len_ge a)) i (by rw [eq, eq])

/-- An injective traversal with at least three vertices remains on a
single marked node. A change of node would cross the same bridge twice. -/
theorem single_node {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {f : Fin n → F.Point} (inj : Function.Injective f)
    (adj : ∀ i, F.Adj (f i) (f (i + 1))) :
    ∀ i, (f i).1 = (f 0).1 := by
  obtain ⟨k, _, mx⟩ := Set.Finite.exists_maximalFor (fun i => F.level (f i).1)
    Set.univ (Set.finite_univ) ⟨0, trivial⟩
  have ub (i) : F.level (f i).1 ≤ F.level (f k).1 :=
    le_of_not_gt fun gt => gt.not_ge (mx (Set.mem_univ i) gt.le)
  let p := fun i => (f i).1 = (f k).1
  suffices h : ∀ i, p i from fun i => (h i).trans (h 0).symm
  by_contra! h
  obtain ⟨i, hi, hi'⟩ := Cycle.exit p ⟨k, rfl⟩ h
  obtain ⟨j, hj, hj'⟩ := Cycle.exit (fun i => ¬ p i) h ⟨k, not_not.mpr rfl⟩
  have hj'' : p (j + 1) := not_not.mp hj'
  unfold p at hi hi' hj hj''
  obtain ⟨e₁, e₂, par₁⟩ := F.down (adj i) (by rw [hi]; exact Ne.symm hi')
    (by rw [hi]; exact ub _)
  obtain ⟨e₃, e₄, par₂⟩ := F.down (F.symm (adj j)) (by rw [hj'']; exact Ne.symm hj)
    (by rw [hj'']; exact ub _)
  rw [hi] at e₁ par₁
  rw [hj''] at e₃ par₂
  have hpar := F.parent _ _ _ par₁ par₂
  have a := inj (e₁.trans e₃.symm)
  have b := inj (e₂.trans ((congrArg F.root hpar).trans e₄.symm))
  exact Cycle.no_return hn i (by rw [b, ← a])

theorem cycle_length {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {f : Fin n → F.Point} (inj : Function.Injective f)
    (adj : ∀ i, F.Adj (f i) (f (i + 1))) : n = F.len (f 0).1 := by
  let a := (f 0).1
  have rep (i) : ∃ b : Fin (F.len a), f i = ⟨a, b⟩ := by
    have hi : (f i).1 = a := F.single_node hn inj adj i
    generalize f i = y at *
    obtain ⟨v, b⟩ := y
    change v = a at hi
    rw [← hi]
    exact ⟨b, rfl⟩
  choose g hg using rep
  refine Cycle.lengths hn g ?_ ?_
  · intro i j e
    exact inj ((hg i).trans (by rw [e, hg j]))
  · intro i
    have e := adj i
    rw [hg, hg, F.same] at e
    exact e

theorem triangleFree : TriangleFree F.Adj := by
  intro x y z ex ey ez
  have hxy : x ≠ y := by rintro rfl; exact F.irreflexive _ ex
  have hyz : y ≠ z := by rintro rfl; exact F.irreflexive _ ey
  have hzx : z ≠ x := by rintro rfl; exact F.irreflexive _ ez
  let f := fun i : Fin 3 => if i = 0 then x else if i = 1 then y else z
  have adj : ∀ i, F.Adj (f i) (f (i+1)) := by
    intro i
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl | rfl | rfl
    · exact ex
    · exact ey
    · exact ez
  have inj : Function.Injective f := by
    intro i j
    have splits : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by intro a; omega
    rcases splits i with rfl | rfl | rfl <;>
      rcases splits j with rfl | rfl | rfl <;>
        simp [f] <;> grind
  have := F.cycle_length le_rfl inj adj
  have := F.len_ge (f 0).1
  omega

end Forest
end Continuum
