module

public import Continuum.BooleanColumns

/-! # Deciding countably many vertices along a descending sequence -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest
open SmallName Value Set Test

variable {P : Type} [Preorder P] {V : Type}

variable {A I D : Type} {p : P}

theorem decide [Countable A] [Nonempty A] (f : A → I → Value P)
    (total : ∀ a, (⨆ i, f a i).atCond p) :
    ∃ g : A → I, ∀ x y z, ∃ q ≤ p,
      (f x (g x)).atCond q ∧ (f y (g y)).atCond q ∧ (f z (g z)).atCond q := by
  obtain ⟨e,onto⟩ := exists_surjective_nat A
  let D := {q : P // q ≤ p}
  have step (n : ℕ) (q : D) :
      ∃ r : D, r.val ≤ q.val ∧ ∃ i, (f (e n) i).atCond r.val := by
    obtain ⟨r,rq,i,h⟩ := (some_at ..).mp (total (e n)) q q.property
    exact ⟨⟨r,rq.trans q.property⟩,rq,i,h⟩
  choose next le value hit using step
  let t := Nat.rec (motive := fun _ => D) (⟨p,le_rfl⟩ : D) next
  have down : Antitone (fun n => (t n).val) := antitone_nat_of_succ_le fun n => le n (t n)
  choose k hk using onto
  let g := fun a => value (k a) (t (k a))
  have ok (a) (n) (lt : k a < n) : (f a (g a)).atCond (t n).val := by
    have u : (f (e (k a)) (g a)).atCond (t (k a+1)).val := hit _ _
    rw [hk] at u
    exact (f a (g a)).down (down lt) u
  refine ⟨g,fun x y z => ?_⟩
  let n := k x + k y + k z + 1
  exact ⟨_,(t n).property,ok x n (by unfold n; omega),ok y n (by unfold n; omega),
    ok z n (by unfold n; omega)⟩

def MonoAt (pat : Triples A) (low : I → I → I → Value P) (c : I → D) (p : P) :=
  ∃ f : A → I → Value P, (∀ a, (⨆ i, f a i).atCond p) ∧
    (∀ x y i j, ∀ q ≤ p, (f x i).atCond q → (f y j).atCond q →
      (x = y ↔ i = j) ∧ c i = c j) ∧
    ∀ x y z i j k, ∀ q ≤ p, pat x y z →
      (f x i).atCond q → (f y j).atCond q → (f z k).atCond q → (low i j k).atCond q

theorem possible_copy [Countable A] [Nonempty A] {pat : Triples A}
    {low : I → I → I → Value P} {c : I → D} (h : MonoAt pat low c p) :
    MonoCopy pat (fun i j k => ∃ q ≤ p, (low i j k).atCond q) c := by
  obtain ⟨f,total,inj,edge⟩ := h
  obtain ⟨g,hit⟩ := decide f total
  have pair (x y) : (x = y ↔ g x = g y) ∧ c (g x) = c (g y) := by
    obtain ⟨q,l,hx,hy,_⟩ := hit x y y
    exact inj x y _ _ q l hx hy
  refine ⟨g,fun x y eq => (pair x y).1.mpr eq,fun x y => (pair x y).2,?_⟩
  intro x y z h
  obtain ⟨q,l,hx,hy,hz⟩ := hit x y z
  exact ⟨q,l,edge x y z _ _ _ q l h hx hy hz⟩

end Continuum.BooleanTest
end
