module

public import Continuum.TableValues

/-! # Names for the three tree predicates and branch certificates -/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Tower.Eval
open Value Iteration.Final BooleanTest

variable {P : Type} [Preorder P] {p : P} {i : ℕ}

abbrev Bits (i : ℕ) (P : Type) [Preorder P] := Fin 3 → Points i → Points i → Value P

def bits (T : Tree i) : Bits i P := fun k u v => Value.const _ (T.bit k u v = true)

def Agrees (p : P) (Z : Bits i P) (T : Tree i) :=
  ∀ k u v, Same p (Z k u v) (bits T k u v)

theorem agrees (p : P) (T : Tree i) : Agrees p (bits T) T :=
  fun _ _ _ _ _ => Iff.rfl

/-- The axioms of LevelTree and the unary predicate with its dummy
coordinate. Existential requirements are dense below every decision. -/
structure Proper (Z : Bits i P) (p : P) : Prop where
  unary : ∀ q ≤ p, ∀ x v, (Z 0 x v).atCond q ↔
    Continuum.Index.rank v = 0 ∧ (⨆ j, Z 2 x j).atCond q
  onto : ∀ j, (⨆ x, Z 2 x j).atCond p
  disjoint : ∀ q ≤ p, ∀ j k x, (Z 2 x j).atCond q → (Z 2 x k).atCond q → j = k
  typed : ∀ q ≤ p, ∀ x y, (Z 1 x y).atCond q → ∀ r ≤ q,
    ∃ s ≤ r, ∃ j k, (Z 2 x j).atCond s ∧ (Z 2 y k).atCond s ∧ j < k
  trans : ∀ q ≤ p, ∀ x y z, (Z 1 x y).atCond q → (Z 1 y z).atCond q → (Z 1 x z).atCond q
  previous : ∀ q ≤ p, ∀ j k y, j < k → (Z 2 y k).atCond q →
    (⨆ x, Z 2 x j ⊓ Z 1 x y).atCond q
  unique : ∀ q ≤ p, ∀ j x y z, (Z 2 x j).atCond q → (Z 1 x z).atCond q →
    (Z 2 y j).atCond q → (Z 1 y z).atCond q → x = y
  linear : ∀ q ≤ p, ∀ x y z, (Z 1 x z).atCond q → (Z 1 y z).atCond q →
    x = y ∨ (Z 1 x y ⊔ Z 1 y x).atCond q

theorem proper (T : Tree i) (p : P) : Proper (bits T) p := by
  have level (u v : Points i) (q : P) :
      (bits T 2 u v).atCond q ↔ u ∈ T.level v := T.bit_two _ _
  have pred (u v : Points i) (q : P) :
      (bits T 1 u v).atCond q ↔ T.pred u v := T.bit_one _ _
  constructor
  · intro q _ x v
    change T.bit 0 x v = true ↔ _
    rw [T.bit_zero,some_at]
    constructor
    · rintro ⟨⟨j,m⟩,h⟩
      exact ⟨h,fun r _ => ⟨r,le_rfl,j,(level ..).mpr m⟩⟩
    · rintro ⟨h,k⟩
      obtain ⟨_,_,j,m⟩ := k q le_rfl
      exact ⟨⟨j,(level ..).mp m⟩,h⟩
  · intro j
    obtain ⟨x,m⟩ := T.onto j
    exact (some_at ..).mpr fun q _ => ⟨q,le_rfl,x,(level ..).mpr m⟩
  · exact fun _ _ _ _ _ h k => T.disjoint ((level ..).mp h) ((level ..).mp k)
  · intro q _ x y h r _
    obtain ⟨j,k,u,v,l⟩ := T.typed ((pred ..).mp h)
    exact ⟨r,le_rfl,j,k,(level ..).mpr u,(level ..).mpr v,l⟩
  · exact fun _ _ _ _ _ h k => (pred ..).mpr (T.trans ((pred ..).mp h) ((pred ..).mp k))
  · intro q _ j k y l h
    obtain ⟨x,⟨a,b⟩,_⟩ := T.previous l ((level ..).mp h)
    exact (some_at ..).mpr fun r _ => ⟨r,le_rfl,x,(level ..).mpr a,(pred ..).mpr b⟩
  · intro q _ j x y z a b c d
    obtain ⟨_,k,_,e,_⟩ := T.typed ((pred ..).mp b)
    have l := T.increasing ((level ..).mp a) e ((pred ..).mp b)
    exact (T.previous l e).unique ⟨(level ..).mp a,(pred ..).mp b⟩
      ⟨(level ..).mp c,(pred ..).mp d⟩
  · intro q _ x y z a b
    rcases T.linear ((pred ..).mp a) ((pred ..).mp b) with h|h|h
    · exact Or.inr (fun r _ => ⟨r,le_rfl,Or.inl ((pred ..).mpr h)⟩)
    · exact Or.inl h
    · exact Or.inr (fun r _ => ⟨r,le_rfl,Or.inr ((pred ..).mpr h)⟩)

/-- Witnesses on any two compatible decisions must agree, and the
predecessor relation holds at each common refinement. -/
structure Through (Z : Bits i P) (p : P) where
  D : Points i → Points i → P → Prop
  below : ∀ {j x q}, D j x q → q ≤ p
  dense : ∀ j q, q ≤ p → ∃ r ≤ q, ∃ x, D j x r
  level : ∀ {j x q}, D j x q → (Z 2 x j).atCond q
  unique : ∀ {j x y q r}, D j x q → D j y r → Compatible q r → x = y
  coherent : ∀ {j k x y q r}, j < k → D j x q → D k y r →
    ∀ s ≤ q, s ≤ r → (Z 1 x y).atCond s

def Through.toBranch {Z : Bits i P} {T : Tree i} (h : Agrees p Z T) (b : Through Z p) :
    BranchDecisions T p where
  D := b.D
  dense := b.dense
  level m := (T.bit_two ..).mp ((h _ _ _ _ (b.below m)).mp (b.level m))
  unique := b.unique
  coherent := by
    rintro j k x y q r l a d ⟨s,u,v⟩
    exact (T.bit_one ..).mp ((h _ _ _ _ (u.trans (b.below a))).mp (b.coherent l a d s u v))

def ofBranch {T : Tree i} (b : BranchDecisions T p) : Through (bits T) p where
  D j x q := q ≤ p ∧ b.D j x q
  below h := h.1
  dense j q l := by
    obtain ⟨r,k,x,h⟩ := b.dense j q l
    exact ⟨r,k,x,k.trans l,h⟩
  level m := (T.bit_two ..).mpr (b.level m.2)
  unique a d := b.unique a.2 d.2
  coherent l a d s u v := (T.bit_one ..).mpr (b.coherent l a.2 d.2 ⟨s,u,v⟩)


abbrev Requests (i : ℕ) (P : Type) [Preorder P] :=
  Fin 3 → Points i → Points i → Bool → Value P

def ask (R : Requests i P) : Value P :=
  close fun p => ∃ Z : Bits i P, Proper Z p ∧ Nonempty (Through Z p) ∧
    ∀ k u v, (reads (Z k u v) (R k u v)).atCond p

theorem ask_iff {R : Requests i P} {T : Tree i}
    (h : ∀ k u v b, Same p (R k u v b) (lit (bits T k u v) b)) :
    Same p (ask R) (branchValue P T) := by
  intro q l
  constructor
  · intro m r d
    obtain ⟨s,k,Z,_,⟨a⟩,ok⟩ := m r d
    have eq : Agrees s Z T := fun c u v =>
      (local_reads _ _ _ (fun b => restrict (h c u v b) (k.trans (d.trans l)))).mp (ok c u v)
    exact ⟨s,k,⟨a.toBranch eq⟩⟩
  · intro m r d
    obtain ⟨s,k,⟨a⟩⟩ := m r d
    refine ⟨s,k,bits T,proper T s,⟨ofBranch a⟩,fun c u v => ?_⟩
    exact (local_reads _ _ _ (fun b => restrict (h c u v b) (k.trans (d.trans l)))).mpr
      (agrees s T c u v)

theorem bit_literal (T : Tree i) (k u v b) :
    lit (bits (P := P) T k u v) b = Value.const P (T.bit k u v = b) := by
  unfold bits
  rw [const_lit]
  cases T.bit k u v <;> rfl


end Continuum.FiniteHeight.Tower.Eval
end
