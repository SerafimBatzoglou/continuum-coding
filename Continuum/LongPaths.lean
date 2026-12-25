import Continuum.AnchoredPaths

/-! # Continuing a node cofinally using the collapsed enumeration of levels -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}

variable {B : Levels P θ ρ} {R : Index ρ → P → Prop}

variable {D : I → Iio h → Value P} {Y : I → Iio h → Path P ρ} {u v : Iio h}

variable {H : Hits P θ (Iio h)}

theorem family_of_chain [LinearOrder I]
    (one : ∀ a u v q, (D a u).atCond q → (D a v).atCond q → u = v)
    (valid : ∀ a u, Through p u.val (B u.val) (Y a u))
    (chain : ∀ a b, a < b → ∀ q ≤ p, ∀ u v, (D a u).atCond q →
      Agree q (min u.val v.val) (Y a u) (Y b v)) : Family p B D Y := by
  refine ⟨fun _ l a u _ => (valid a u).down l,?_⟩
  intro q l a b u v d e
  rcases lt_trichotomy a b with t|rfl|t
  · exact chain a b t q l u v d
  · obtain rfl := one _ _ _ _ d e
    exact Agree.refl _ _ _
  rw [min_comm]
  exact (chain b a t q l v u e).symm

def Progress (p : P) (B : Levels P θ ρ) (D : I → Iio h → Value P)
    (Y : I → Iio h → Path P ρ) (u : Iio h) (x : Path P ρ) (v : Iio h) (y : Path P ρ) :=
  Through p v.val (B v.val) y ∧ Agree p (min u.val v.val) x y ∧
    ∀ q ≤ p, ∀ a w, (D a w).atCond q → Agree q (min w.val v.val) (Y a w) y

theorem paths (g : Normal p h B) (s : Resources P θ ρ)
    (m : Through p u.val (B u.val) x) (H : Hits P θ (Iio h)) :
    ∃ Y, Family p B H.R Y ∧ ∀ a v, Agree p (min u.val v.val) x (Y a v) := by
  let D (j : Index θ) (a : Iio j) := H.R a.val
  have next (j : Index θ) (Y : Iio j → Iio h → Path P ρ) (v : Iio h) :
      ∃ y, Family p B (D j) Y → (∀ a w, Agree p (min u.val w.val) x (Y a w)) →
        Progress p B (D j) Y u x v y := by
    by_cases ok : Family p B (D j) Y ∧ ∀ a w, Agree p (min u.val w.val) x (Y a w)
    · obtain ⟨y,d⟩ := ok.1.follow g s (Index.small j) (fun a => H.single a.val) m ok.2 v
      exact ⟨y,fun _ _ => d⟩
    exact ⟨x,fun f e => False.elim (ok ⟨f,e⟩)⟩
  choose step good using next
  let Y := wellFounded_lt.fix (C := fun _ : Index θ => Iio h → Path P ρ)
    (fun j prev => step j (fun a => prev a.val a.property))
  have eq (j : Index θ) : Y j = step j (fun a => Y a.val) := WellFounded.fix_eq _ _ _
  have ok (j : Index θ) : ∀ v, Progress p B (D j) (fun a => Y a.val) u x v (Y j v) := by
    induction j using WellFounded.induction (wellFounded_lt (α := Index θ)) with
    | h j ih =>
      intro v
      rw [eq j]
      apply good
      · apply family_of_chain (fun a => H.single a.val)
        · exact fun a w => (ih a.val a.property w).1
        intro a b d q l y z e
        exact (ih b.val b.property z).2.2 q l ⟨a.val,d⟩ y e
      exact fun a w => (ih a.val a.property w).2.1
  exact ⟨Y,family_of_chain H.single (fun a v => (ok a v).1)
    (fun a b d q l y z e => (ok b z).2.2 q l ⟨a,d⟩ y e),fun a v => (ok a v).2.1⟩



theorem cofinal (g : Normal p h B) (s : Resources P θ ρ)
    (m : Through p u.val (B u.val) x) :
    ∃ y, Reaches p h B y ∧ Agree p u.val x y := by
  obtain ⟨H⟩ := s.cover h
  obtain ⟨Y,f,k⟩ := paths g s m H
  have a := f.anchor m k
  refine ⟨_,?_,(a.agrees (u := u) le_rfl (a := none) rfl).symm⟩
  intro i t
  apply Through.dense
  intro q d
  obtain ⟨r,e,b,v⟩ := H.onto ⟨i,t⟩ q
  exact ⟨r,e,a.valid r (e.trans d) (some b) ⟨i,t⟩ v |>.change
    (a.agrees (a := some b) (u := ⟨i,t⟩) (e.trans d) v).symm⟩

end Continuum.Preparation.Batch.Grove
end
