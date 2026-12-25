module

public import Continuum.IterationExact
public import Continuum.Source

/-! # Presentations added by forcing

A presentation of ω+i is given by a name for a bijection with the
fixed presentation of that order. Its finite traces record both directions
of the bijection. They need not be realized by ground generic filters.
-/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest
open Value SmallName Language

variable {P : Type} [Preorder P] {p q r : P} {u : Seq}

structure PermutationAt (p : P) where
  graph : ℕ → ℕ → Value P
  total : ∀ i, (⨆ j, graph i j).atCond p
  onto : ∀ j, (⨆ i, graph i j).atCond p
  bij : ∀ q ≤ p, ∀ i j k l, (graph i j).atCond q → (graph k l).atCond q → (i = k ↔ j = l)

namespace PermutationAt
variable (F : PermutationAt p)

def Traces (q : P) (e : Equiv.Perm ℕ) : Prop :=
  ∀ n : ℕ, ∃ r ≤ q, ∀ i ≤ n,
    (F.graph i (e i)).atCond r ∧ (F.graph (e.symm i) i).atCond r

theorem Traces.weaken {F : PermutationAt p} {e : Equiv.Perm ℕ}
    (h : F.Traces r e) (l : r ≤ q) : F.Traces q e := by
  intro n
  obtain ⟨s,sr,t⟩ := h n
  exact ⟨s,sr.trans l,t⟩

/-- A descending sequence decides longer and longer finite pieces of
both maps. No condition deciding an entire permutation is used. -/
theorem trace (qp : q ≤ p) : ∃ e, F.Traces q e := by
  let D := {s : P // s ≤ q}
  have step (i : ℕ) (s : D) :
      ∃ r : D, r.val ≤ s.val ∧ ∃ j k, (F.graph i j).atCond r.val ∧
        (F.graph k i).atCond r.val := by
    obtain ⟨t,ts,j,hj⟩ := (some_at ..).mp (F.total i) s.val (s.property.trans qp)
    obtain ⟨r,rt,k,hk⟩ := (some_at ..).mp (F.onto i) t (ts.trans (s.property.trans qp))
    exact ⟨⟨r,rt.trans (ts.trans s.property)⟩,rt.trans ts,j,k,Value.down _ rt hj,hk⟩
  choose next le a b f g using step
  let s := Nat.rec (motive := fun _ => D) (⟨q,le_rfl⟩ : D) next
  have dec : Antitone (fun n => (s n).val) := antitone_nat_of_succ_le fun n => le n (s n)
  let x := fun i => a i (s i)
  let y := fun i => b i (s i)
  have both (n i) (l : i ≤ n) :
      (F.graph i (x i)).atCond (s (n+1)).val ∧ (F.graph (y i) i).atCond (s (n+1)).val :=
    ⟨Value.down _ (dec (Nat.succ_le_succ l)) (f i (s i)),
      Value.down _ (dec (Nat.succ_le_succ l)) (g i (s i))⟩
  have pair (i j) : i = y j ↔ x i = j :=
    F.bij _ ((s (max i j+1)).property.trans qp) _ _ _ _
      (both _ i (le_max_left i j)).1 (both _ j (le_max_right i j)).2
  let e : Equiv.Perm ℕ := ⟨x,y,fun i => ((pair i (x i)).mpr rfl).symm,
    fun j => (pair (y j) j).mp rfl⟩
  exact ⟨e,fun n => ⟨_,(s (n+1)).property,both n⟩⟩

theorem Traces.fixed {F : PermutationAt p} {e : Equiv.Perm ℕ} (t : F.Traces q e)
    (qp : q ≤ p) {i j} (hit : (F.graph i j).atCond q) : e i = j := by
  obtain ⟨r,rq,h⟩ := t i
  exact (F.bij _ (rq.trans qp) _ _ _ _ (h _ le_rfl).1 (Value.down _ rq hit)).mp rfl

theorem Traces.back {F : PermutationAt p} {e : Equiv.Perm ℕ} (t : F.Traces q e)
    (qp : q ≤ p) {i j} (hit : (F.graph j i).atCond q) : e.symm i = j :=
  e.symm_apply_eq.mpr (t.fixed qp hit).symm

def constant (p : P) (e : Equiv.Perm ℕ) : PermutationAt p where
  graph i j := Value.const P (e i = j)
  total i := (some_at ..).mpr fun r _ => ⟨r,le_rfl,e i,rfl⟩
  onto j := (some_at ..).mpr fun r _ => ⟨r,le_rfl,e.symm j,e.apply_symm_apply _⟩
  bij _ _ i j k l a b := by
    change e i = j at a
    change e k = l at b
    rw [← a,← b,e.injective.eq_iff]

theorem constant_trace (p q : P) (e : Equiv.Perm ℕ) : (constant p e).Traces q e :=
  fun _ => ⟨q,le_rfl,fun _ _ => ⟨rfl,e.apply_symm_apply _⟩⟩

theorem constant_unique {e f : Equiv.Perm ℕ} (h : (constant p e).Traces q f) : f = e := by
  ext i
  obtain ⟨_,_,t⟩ := h i
  exact (show e i = f i from (t _ le_rfl).1).symm

end PermutationAt

namespace Presented

def word (u : Seq) (e : Equiv.Perm ℕ) : Seq :=
  fun n => u (Cantor.pair (e (Cantor.unpair n).1) (e (Cantor.unpair n).2))

theorem pair (u : Seq) (e : Equiv.Perm ℕ) (i j) :
    word u e (Cantor.pair i j) = u (Cantor.pair (e i) (e j)) := by simp [word]

theorem presents_iff (j : Mu) (t : Seq) :
    Presents t j ↔ ∃ e, word (Tags.rep j) e = t := by
  constructor
  · intro h
    obtain ⟨e,he⟩ := h.iso (Tags.represents j)
    refine ⟨e,?_⟩
    funext n
    exact (he _ _).symm.trans (congrArg t (Cantor.pair_unpair n))
  · rintro ⟨e,rfl⟩
    exact (Tags.represents j).congr ⟨e,pair _ _⟩

def node (u : Seq) (e : Equiv.Perm ℕ) (n : ℕ) :=
  Presentation.truncate u (word u e) e (pair _ _) n

/-- Deciding finitely many entries of the permutation and its inverse
fixes one node in the universal forest, including all its stored bits. -/
theorem fix_node (F : PermutationAt p) (qp : q ≤ p) (u : Seq) (n : ℕ) :
    ∃ r ≤ q, ∀ e f, F.Traces r e → F.Traces r f → node u e n = node u f n := by
  obtain ⟨e,t⟩ := F.trace qp
  let k (i : ℕ) := max i (max (Cantor.unpair i).1 (Cantor.unpair i).2)
  let N := (Finset.range (n+1)).sup k
  obtain ⟨r,rq,h⟩ := t N
  have le (i) (hi : i ≤ n) : k i ≤ N :=
    Finset.le_sup (f := k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have eq (g) (hg : F.Traces r g) : node u g n = node u e n := by
    refine Presentation.agree rfl ?_
    intro i hi
    change i ≤ n at hi
    have m := le i hi
    have a (j) (hj : j ≤ N) := hg.fixed (rq.trans qp) (h j hj).1
    have l := (le_max_left _ _).trans m
    have w := (le_max_right _ _).trans m
    simp only [node,Presentation.truncate,ite_eq_left hi,word,a i l,
      hg.back (rq.trans qp) (h i l).2,a _ ((le_max_left _ _).trans w),
      a _ ((le_max_right _ _).trans w)]
  exact ⟨r,rq,fun g f hg hf => (eq _ hg).trans (eq _ hf).symm⟩

end Presented
end Continuum.BooleanTest
end
