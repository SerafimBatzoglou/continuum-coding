module

public import Continuum.SmallName

/-! # Bounded forcing commutes with exact projections -/

@[expose] public section
namespace Continuum.SmallName
open Cardinal Language

variable {κ : Cardinal.{0}} {P R : Type}

variable [Preorder P] [Preorder R]

/-- The extension map adds no restrictions on fresh coordinates. -/
structure Extension (P R : Type) [Preorder P] [Preorder R] where
  send : P → R
  proj : R → P
  mono : Monotone proj
  lift : ∀ p q, q ≤ proj p → ∃ r ≤ p, proj r = q
  le : ∀ p q, p ≤ send q ↔ proj p ≤ q

namespace Extension
variable (e : Extension P R)

theorem joint_iff (p : R) (a : P) (f : P → Prop) (g : R → Prop)
    (h : ∀ r, g r ↔ f (e.proj r)) :
    joint p (e.send a) g ↔ joint (e.proj p) a f := by
  constructor
  · intro yes q qp qa
    obtain ⟨r,rp,rfl⟩ := e.lift p q qp
    exact (h r).mp (yes r rp ((e.le r a).mpr qa))
  · intro yes r rp ra
    exact (h r).mpr (yes _ (e.mono rp) ((e.le _ _).mp ra))

theorem dense_iff (p : R) (f : P → Prop) (g : R → Prop)
    (h : ∀ r, g r ↔ f (e.proj r)) :
    dense p g ↔ dense (e.proj p) f := by
  constructor
  · intro yes q qp
    obtain ⟨r,rp,rfl⟩ := e.lift p q qp
    obtain ⟨s,sr,ok⟩ := yes _ rp
    exact ⟨_,e.mono sr,(h s).mp ok⟩
  · intro yes r rp
    obtain ⟨q,qr,ok⟩ := yes _ (e.mono rp)
    obtain ⟨s,sr,rfl⟩ := e.lift r q qr
    exact ⟨_,sr,(h s).mpr ok⟩

theorem same_iff (x y : SmallName κ P) (p : R) :
    same (x.map e.send) (y.map e.send) p ↔ same x y (e.proj p) := by
  induction x generalizing y p with
  | node I h a x ih =>
    cases y with
    | node J k b y =>
      simp only [map,same,Function.comp_apply]
      apply and_congr
      · refine forall_congr' fun i => e.joint_iff _ _ _ _ fun r =>
          e.dense_iff _ _ _ fun s => exists_congr fun j => ?_
        exact and_congr (e.le s _) (ih i (y j) s)
      · refine forall_congr' fun j => e.joint_iff _ _ _ _ fun r =>
          e.dense_iff _ _ _ fun s => exists_congr fun i => ?_
        exact and_congr (e.le s _) (ih i (y j) s)

theorem member_iff (x y : SmallName κ P) (p : R) :
    member (x.map e.send) (y.map e.send) p ↔ member x y (e.proj p) := by
  cases y with
  | node I h a y =>
    rw [map,member,member]
    exact e.dense_iff _ _ _ fun r => exists_congr fun i =>
      and_congr (e.le _ _) (e.same_iff x (y i) r)

theorem check_iff {α : Type} (f : Matrix α) (v : α → SmallName κ P) (p : R) :
    check f (map e.send ∘ v) p ↔ check f v (e.proj p) := by
  induction f generalizing p with
  | mem i j => rw [check,check]; exact e.member_iff _ _ p
  | eq i j => rw [check,check]; exact e.same_iff _ _ p
  | neg f ih =>
    rw [check,check]
    constructor
    · intro no q le yes
      obtain ⟨r,rp,rfl⟩ := e.lift p q le
      exact no _ rp ((ih v r).mpr yes)
    · exact fun no r rp yes => no _ (e.mono rp) ((ih v r).mp yes)
  | and f g ih jh =>
    rw [check,check]
    exact and_congr (ih v p) (jh v p)
  | all i f ih =>
    have eq (x : SmallName κ P) :
        Matrix.add (map e.send ∘ v) (map e.send x) = map e.send ∘ Matrix.add v x := by
      funext i
      cases i <;> rfl
    rw [check,check,Function.comp_apply]
    cases v i with
    | node I h a x =>
      simp only [map,ball,Function.comp_apply]
      refine forall_congr' fun j => e.joint_iff _ _ _ _ fun r => ?_
      rw [eq]
      exact ih _ _

end Extension

end Continuum.SmallName
