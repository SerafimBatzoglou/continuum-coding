module

public import Continuum.ReplyFronts

/-! # A single graph retaining all replies on a forcing cone -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest.Game
open Value SmallName

variable {U : Type} {P : Type} [Preorder P] {p q : P} {n k : ℕ}
    {D : Positions U → P → Prop} {live : ℕ → Value P}

structure Play (D : Positions U → P → Prop) (live : ℕ → Value P) (p : P) where
  front : ∀ n, Front D p n
  next : ∀ n, (front n).Extends (front (n+1))
  answer : ∀ n, (front (n+1)).Decides live

namespace Play

def run [DecidableEq U] (R : Replies D live) (h : Clear D ∅ p) : Play D live p :=
  let f : ∀ n, Front D p n := Nat.rec (Front.start h) (fun _ F => (F.advance R).choose)
  ⟨f,fun n => ((f n).advance R).choose_spec.1,
    fun n => ((f n).advance R).choose_spec.2⟩

variable (A : Play D live p)

theorem later (l : n ≤ k) : (A.front n).Extends (A.front k) := by
  induction k, l using Nat.le_induction with
  | base => exact fun r => ⟨r,le_rfl,Finset.Subset.refl _⟩
  | succ k _ ih => exact Front.trans ih (A.next k)

def seen (s : Positions U) (q : P) :=
  ∃ n, ∃ r : (A.front n).cut, q ≤ r.val ∧ s ⊆ (A.front n).pos r

theorem seen_down {s : Positions U} {r : P} (h : A.seen s q) (l : r ≤ q) : A.seen s r := by
  obtain ⟨n,u,k,a⟩ := h
  exact ⟨n,u,l.trans k,a⟩

theorem common [DecidableEq U] {s t : Positions U} (a : A.seen s q) (b : A.seen t q) : A.seen (s ∪ t) q := by
  have aux {n k} (r : (A.front n).cut) (u : (A.front k).cut)
      (hr : q ≤ r.val) (hu : q ≤ u.val) (l : n ≤ k) :
      (A.front n).pos r ⊆ (A.front k).pos u := by
    obtain ⟨v,d,j⟩ := A.later l u
    have e : r = v := Subtype.ext (by
      by_contra ne
      exact (A.front n).anti r.property v.property ne ⟨q,hr,hu.trans d⟩)
    exact e.symm ▸ j
  obtain ⟨n,r,l,h⟩ := a
  obtain ⟨k,u,d,g⟩ := b
  rcases le_total n k with j|j
  · exact ⟨k,u,d,Finset.union_subset (h.trans (aux r u l d j)) g⟩
  · exact ⟨n,r,l,Finset.union_subset h (g.trans (aux u r d l j))⟩

def graph (i : ℕ) (a : U) := close (A.seen {(i,a)})

theorem total (n : ℕ) (q : P) (l : q ≤ p) (h : (live n).atCond q) :
    (⨆ i, A.graph n i).atCond q := by
  rw [some_at]
  intro r k
  obtain ⟨u,s,d,b⟩ := (A.front (n+1)).pred r (k.trans l)
  rcases A.answer n u with off|⟨a,m⟩
  · exact False.elim (off s b (Value.down _ (d.trans k) h))
  · exact ⟨s,d,a,fun t j => ⟨t,le_rfl,n+1,u,j.trans b,Finset.singleton_subset_iff.mpr m⟩⟩

theorem pair [DecidableEq U] {i j : ℕ} {a b : U}
    (h : (A.graph i a).atCond q) (g : (A.graph j b).atCond q) :
    dense q fun r => ∃ s, Clear D s r ∧ (i,a) ∈ s ∧ (j,b) ∈ s ∧ (i = j → a = b) := by
  intro u l
  obtain ⟨v,d,k⟩ := h u l
  obtain ⟨w,e,o⟩ := g v (d.trans l)
  obtain ⟨n,z,t,m⟩ := A.common (A.seen_down k e) o
  have x := m (show (i,a) ∈ ({(i,a)} ∪ {(j,b)} : Positions U) by simp)
  have y := m (show (j,b) ∈ ({(i,a)} ∪ {(j,b)} : Positions U) by simp)
  exact ⟨w,e.trans d,_,fun r b => (A.front n).clear z r (b.trans t),x,y,
    fun eq => (A.front n).unique z j a b (eq ▸ x) y⟩

theorem triple [DecidableEq U] {i j k : ℕ} {a b c : U}
    (h : (A.graph i a).atCond q) (g : (A.graph j b).atCond q) (f : (A.graph k c).atCond q) :
    dense q fun r => ∃ s, Clear D s r ∧ (i,a) ∈ s ∧ (j,b) ∈ s ∧ (k,c) ∈ s := by
  intro u l
  obtain ⟨v,d,t⟩ := h u l
  obtain ⟨w,e,o⟩ := g v (d.trans l)
  obtain ⟨z,m,y⟩ := f w (e.trans (d.trans l))
  obtain ⟨n,r,b',s⟩ := A.common (A.seen_down (A.common (A.seen_down t e) o) m) y
  exact ⟨z,m.trans (e.trans d),_,fun q j => (A.front n).clear r q (j.trans b'),
    s (by simp),s (by simp),s (by simp)⟩

end Play
end Continuum.BooleanTest.Game
end
