import OmegaAD.Petals

/-! Exact unions of finite partial functions. -/
noncomputable section
namespace OmegaAD.Partial
open Continuum Set
variable {X Y : Type} {p q r : Cohen X Y} {x : X} {y : Y}

def Agree (p q : Cohen X Y) := ∀ x ∈ p.supp ∩ q.supp, p.val x = q.val x

theorem agree (a : r ≤ p) (b : r ≤ q) : Agree p q :=
  fun x h => (a x h.1).symm.trans (b x h.2)

theorem mem {p : Cohen X Y} (e : p.val x = some y) : x ∈ p.supp :=
  by simp [Cohen.supp,e]

theorem mono (a : p ≤ q) (e : q.val x = some y) : p.val x = some y :=
  (a x (mem e)).trans e

theorem sub (a : p ≤ q) : q.supp ⊆ p.supp :=
  fun x hx k => hx ((a x hx).symm.trans k)

open Classical in
def union (p q : Cohen X Y) : Cohen X Y where
  val x := if x ∈ p.supp then p.val x else q.val x
  fin := (p.fin.union q.fin).subset fun x h => by
    by_cases m : x ∈ p.supp
    · exact Or.inl m
    · exact Or.inr (by simpa [m] using h)

theorem left (p q : Cohen X Y) : union p q ≤ p :=
  fun x h => by simp [union,h]

theorem right (e : Agree p q) : union p q ≤ q := by
  intro x h
  by_cases k : x ∈ p.supp
  · simpa [union,k] using e x ⟨k,h⟩
  · simp [union,k]

theorem cases (e : (union p q).val x = some y) :
    p.val x = some y ∨ q.val x = some y := by
  by_cases h : x ∈ p.supp
  · exact Or.inl (by simpa [union,h] using e)
  · exact Or.inr (by simpa [union,h] using e)

theorem used (e : x ∈ (union p q).supp) : x ∈ p.supp ∨ x ∈ q.supp := by
  by_cases h : x ∈ p.supp
  · exact Or.inl h
  · change (union p q).val x ≠ none at e
    simp [union,h] at e
    exact Or.inr e

theorem below (a : r ≤ p) (b : r ≤ q) : r ≤ union p q := by
  intro x h
  by_cases k : x ∈ p.supp
  · simpa [union,k] using a x k
  · simpa [union,k] using b x ((used h).resolve_left k)

theorem lift (p : Cohen X Y) (s : Set X) : p ≤ p.restrict s := by
  intro x h
  by_cases e : x ∈ s
  · simp [Cohen.restrict,e]
  · exact (h (by simp [Cohen.restrict,e])).elim

theorem restrict_iff (s : Set X) :
    x ∈ (p.restrict s).supp ↔ x ∈ p.supp ∧ x ∈ s := by
  by_cases h : x ∈ s <;> simp [Cohen.supp,Cohen.restrict,h]

theorem cut (s : Set X) : (p.restrict s).val x = some y ↔ p.val x = some y ∧ x ∈ s := by
  by_cases h : x ∈ s <;> simp [Cohen.restrict,h]

theorem cover {s : Set X} (u : p.supp ⊆ s) (k : q ≤ p) : q.restrict s ≤ p := by
  intro x h
  simpa [Cohen.restrict,u h] using k x h

theorem of_cut {s : Set X} (k : q ≤ p.restrict s) (e : p.val x = some y) (h : x ∈ s) :
    q.val x = some y := mono k ((cut s).mpr ⟨e,h⟩)

end OmegaAD.Partial
