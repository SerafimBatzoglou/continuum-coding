module

public import Continuum.OrdinalTest

/-! # Coherent replies to the local omission test on a forcing cone

If a position admits no refutation on any subcone, an active challenge
must have some reply that remains unrefuted on a smaller cone. Successive
maximal antichains retain those replies and define one Boolean graph. -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest.Game
open Value SmallName

abbrev Positions (U : Type) := Finset (ℕ × U)
abbrev Pos := Positions Kappa

variable {U : Type} {P : Type} [Preorder P] {p q : P} {n k : ℕ}

def Clear (D : Positions U → P → Prop) (s : Positions U) (p : P) := ∀ q ≤ p, ¬ D s q

structure Replies [DecidableEq U] (D : Positions U → P → Prop) (live : ℕ → Value P) : Prop where
  step : ∀ s p i, (live i).atCond p → (∀ a, dense p (D (insert (i,a) s))) → D s p

variable {D : Positions U → P → Prop} {live : ℕ → Value P}

structure Front (D : Positions U → P → Prop) (p : P) (n : ℕ) where
  cut : Set P
  below : ∀ r : cut, r.val ≤ p
  anti : cut.Pairwise Incompatible
  pred : ∀ q ≤ p, ∃ r : cut, Compatible q r.val
  pos : cut → Positions U
  early : ∀ r i a, (i,a) ∈ pos r → i < n
  unique : ∀ r i a b, (i,a) ∈ pos r → (i,b) ∈ pos r → a = b
  clear : ∀ r, Clear D (pos r) r.val

namespace Front

def start (h : Clear D ∅ p) : Front D p 0 where
  cut := {p}
  below r := le_of_eq r.property
  anti := Set.pairwise_singleton _ _
  pred q l := ⟨⟨p,rfl⟩,q,le_rfl,l⟩
  pos _ := ∅
  early _ _ _ h := False.elim (Finset.notMem_empty _ h)
  unique _ _ _ _ h := False.elim (Finset.notMem_empty _ h)
  clear r q l := h q (l.trans (le_of_eq r.property))

def Extends (F : Front D p n) (G : Front D p k) :=
  ∀ s : G.cut, ∃ r : F.cut, s.val ≤ r.val ∧ F.pos r ⊆ G.pos s

theorem trans {F : Front D p n} {G : Front D p k} {m : ℕ} {H : Front D p m}
    (a : Extends F G) (b : Extends G H) : Extends F H := by
  intro t
  obtain ⟨s,l,i⟩ := b t
  obtain ⟨r,k,j⟩ := a s
  exact ⟨r,l.trans k,j.trans i⟩

def Decides (G : Front D p (n+1)) (live : ℕ → Value P) :=
  ∀ s : G.cut, (live n).no.atCond s.val ∨ ∃ a, (n,a) ∈ G.pos s

theorem advance [DecidableEq U] (R : Replies D live) (F : Front D p n) :
    ∃ G : Front D p (n+1), Extends F G ∧ Decides G live := by
  let S : Set P := {q | ∃ r : F.cut, q ≤ r.val ∧ ∃ s : Positions U, Clear D s q ∧
    ((s = F.pos r ∧ (live n).no.atCond q) ∨ ∃ a, s = insert (n,a) (F.pos r))}
  have enough : dense p (· ∈ S) := by
    intro q l
    obtain ⟨r,t,k,j⟩ := F.pred q l
    obtain ⟨u,b,on|off⟩ := casesAt (live n) t
    · have h : ¬ ∀ a, dense u (D (insert (n,a) (F.pos r))) :=
        fun g => F.clear r u (b.trans j) (R.step _ _ _ on g)
      unfold dense at h
      push Not at h
      obtain ⟨a,v,d,w⟩ := h
      exact ⟨v,d.trans (b.trans k),r,d.trans (b.trans j),_,w,.inr ⟨a,rfl⟩⟩
    · exact ⟨u,b.trans k,r,b.trans j,_,fun z m => F.clear r z (m.trans (b.trans j)),
        .inl ⟨rfl,off⟩⟩
  obtain ⟨T,sub,anti,maximal⟩ := antichain S
  choose r le s clear cases using fun q : T => show ∃ r : F.cut, q.val ≤ r.val ∧
    ∃ s : Positions U, Clear D s q.val ∧ ((s = F.pos r ∧ (live n).no.atCond q.val) ∨
      ∃ a, s = insert (n,a) (F.pos r)) from sub q.property
  have small (q : T) (i a) (m : (i,a) ∈ s q) : i < n+1 := by
    rcases cases q with ⟨e,_⟩|⟨b,e⟩
    · rw [e] at m
      exact Nat.lt_succ_of_lt (F.early _ _ _ m)
    · rw [e,Finset.mem_insert,Prod.mk.injEq] at m
      exact m.elim (fun h => h.1.symm ▸ Nat.lt_succ_self n)
        (fun h => Nat.lt_succ_of_lt (F.early _ _ _ h))
  have uniq (q : T) (i a b) (h : (i,a) ∈ s q) (g : (i,b) ∈ s q) : a = b := by
    rcases cases q with ⟨e,_⟩|⟨c,e⟩
    · rw [e] at h g
      exact F.unique _ _ _ _ h g
    · rw [e,Finset.mem_insert,Prod.mk.injEq] at h g
      rcases h with ⟨rfl,rfl⟩|h <;> rcases g with ⟨e,d⟩|g
      · exact d.symm
      · exact False.elim ((lt_irrefl _) (F.early _ _ _ g))
      · exact False.elim ((F.early _ _ _ h).ne e)
      · exact F.unique _ _ _ _ h g
  have pred (q) (l : q ≤ p) : ∃ r : T, Compatible q r.val := by
    obtain ⟨u,b,g⟩ := enough q l
    obtain ⟨v,m,w,d,j⟩ := maximal u g
    exact ⟨⟨v,m⟩,w,d.trans b,j⟩
  refine ⟨⟨T,fun q => (le q).trans (F.below _),anti,pred,s,small,uniq,clear⟩,?_,?_⟩
  · intro q
    refine ⟨r q,le q,?_⟩
    change _ ⊆ s q
    rcases cases q with ⟨e,_⟩|⟨a,e⟩
    · rw [e]
    · rw [e]; exact Finset.subset_insert _ _
  · intro q
    rcases cases q with ⟨_,off⟩|⟨a,e⟩
    · exact .inl off
    · exact .inr ⟨a,show (n,a) ∈ s q by rw [e]; simp⟩

end Front
end Continuum.BooleanTest.Game
end
