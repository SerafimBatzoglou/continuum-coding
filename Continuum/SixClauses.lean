module

public import Continuum.CertificateValues

/-! # The six clauses for the complete graph in the final forcing

All comparisons are local. A list in the lower bound clause may be
new, as may every candidate subset, bit, presentation and club.
-/

@[expose] public section
noncomputable section
namespace Continuum.Iteration.Final
open Cardinal Set Value StationaryName BooleanTest FiniteHeight
open FiniteHeight.Tower.Eval (graph asBottom graph_eq)

variable {P : Type} [Preorder P] {n : ℕ} {ρ : Cardinal.{0}}

/-- The six clauses in §2 on names of the indicated types. In (L) even
a list indexed by all of K misses a real on every cone. In (N) one can
use ground clubs locally. -/
structure Clauses (n : ℕ) (P : Type) [Preorder P] : Prop where
  lower : ∀ Y : Points (n+1) → ℕ → Value P, ∃ x : ℕ → Value P, ∀ i p,
    ¬ ∀ k, Same p (x k) (Y i k)
  total : ∀ b : Output (n+1), ∃ Y d, graph (n := n) P b Y d = ⊤
  onto : ∀ Y : Name (K (n+1)) P, ∃ b d, graph (n := n) P b Y d = ⊤
  unique : ∀ b Y Z d e p, (graph (n := n) P b Y d).atCond p →
    (graph P b Z e).atCond p → (∀ i, Same p (Y i) (Z i)) ∧ Same p d e
  positive : ∀ b Y p, (graph (n := n) P b Y ⊤).atCond p → StationaryAt Y p
  negative : ∀ b Y p, (graph (n := n) P b Y ⊥).atCond p → ∀ q ≤ p,
    ∃ r ≤ q, ∃ C : Set (Points (n+1)), IsClub C ∧ ∀ i ∈ C, ((Y i)ᶜ).atCond r

theorem ground_miss (club : Jech113a) (ccc : CCC P) (reg : RegularHeight ρ)
    {Y : Name ρ P} {q : P} (no : ¬ StationaryAt Y q) :
    ∃ r ≤ q, ∃ C : Set (Index ρ), IsClub C ∧ ∀ i ∈ C, ((Y i)ᶜ).atCond r := by
  unfold StationaryAt at no
  push Not at no
  obtain ⟨s,l,c,h,bad⟩ := no
  rw [some_at] at bad
  unfold SmallName.dense at bad
  push Not at bad
  obtain ⟨t,k,d⟩ := bad
  obtain ⟨r,u,C,g,m⟩ := club _ reg P (chain reg ccc) c t (h.down k)
  refine ⟨r,u.trans (k.trans l),C,g,fun i hi a w e => ?_⟩
  exact d a (w.trans u) i ⟨e,Value.down _ w (m i hi)⟩

variable {m : ℕ} {B : Set Mu} {z : B × Kappa → Mu → Mu} {L : Bottom m}
    {e : ∀ j, Numbered (L j)} {D : Plan (Family z e)} {X : Blocks.Entries D}

theorem Result.fresh (res : Result D X) (Y : Points m → ℕ → Value D.Cond) :
    ∃ b, ∀ i p, ¬ ∀ k, Same p (real D b k) (Y i k) := by
  let H (i : Points m) (b : Output m) (p : D.Cond) := ∀ k, Same p (real D b k) (Y i k)
  have bound (i : Points m) : ∃ a : Output m, ∀ b p, H i b p → b < a := by
    have count := res.ccc.countable_decisions (H i) (by
      rintro a b p q h g ⟨r,u,v⟩
      by_contra ne
      obtain ⟨s,l,k,w,d⟩ := res.distinct a b ne r
      exact d s le_rfl ((g k s (l.trans v)).mpr ((h k s (l.trans u)).mp w)))
    let U := {b | ∃ p, H i b p}
    let _ : Countable U := count.to_subtype
    have sz : #U < length m := mk_le_aleph0.trans_lt (regular m).unct
    obtain ⟨a,ha⟩ := (regular m).strict_bound sz Subtype.val
    exact ⟨a,fun b p h => ha ⟨b,p,h⟩⟩
  choose f hf using bound
  have small : #(Points m) < length m :=
    (mk_ord_toType _).trans_lt (strict (Nat.lt_succ_self _))
  obtain ⟨b,hb⟩ := (regular m).strict_bound small f
  exact ⟨b,fun i p h => lt_asymm (hb i) (hf i b p h)⟩


section
variable {a : Set (Points 1)} {W : Tower.Tab (n+1)} {F : Tower.Family (n+1)}
    {e : ∀ j, Numbered (asBottom F j)} {D : Plan (Family z e)} {X : Blocks.Entries D}

theorem Result.clauses (res : Result D X) (club : Jech113a) (ha : B = Preparation.requested a)
    (s : Tower.Supply a n W) (c : Tower.Correct W F) :
    Clauses n D.Cond := by
  have eq := graph_eq club res.ccc (res.key_iff ha) s c
  constructor
  · intro Y
    obtain ⟨b,h⟩ := res.fresh Y
    exact ⟨real D b,h⟩
  · intro b
    refine ⟨Blocks.full X b,StationaryName.tag (Blocks.full X b),?_⟩
    rw [eq]
    exact top_unique fun p _ => (res.row_iff ..).mpr
      ⟨fun _ _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  · intro Y
    obtain ⟨b,h⟩ := res.all_subsets Y
    exact ⟨b,StationaryName.tag Y,(eq ..).trans h⟩
  · intro b Y Z d w p g h
    rw [eq] at g h
    exact res.single b g h
  · intro b Y p h
    rw [eq] at h
    exact (res.correct_bit b Y _ h p le_rfl).mp trivial
  · intro b Y p h q l
    rw [eq] at h
    exact ground_miss club res.ccc (Tower.regular n)
      fun st => (res.correct_bit b Y _ h q l).mpr st

end


end Continuum.Iteration.Final
end
