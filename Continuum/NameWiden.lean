module

public import Continuum.NameCompression

/-! # Bounded formulas are unchanged when the ambient bound on names increases -/

@[expose] public section
namespace Continuum.SmallName
open Cardinal Language

variable {κ : Cardinal.{0}} {P R : Type}

variable {μ : Cardinal.{0}} (le : κ ≤ μ) [Preorder P]

theorem widen_same (x y : SmallName κ P) (p : P) :
    same (widen le x) (widen le y) p ↔ same x y p := by
  induction x generalizing y p with
  | node I s a x ih =>
    cases y with
    | node J t b y =>
      simp only [widen,same,joint,dense,ih]

theorem widen_member (x y : SmallName κ P) (p : P) :
    member (widen le x) (widen le y) p ↔ member x y p := by
  cases y
  simp only [widen,member,dense,widen_same]

theorem widen_check {α : Type} (f : Matrix α) (v : α → SmallName κ P) (p : P) :
    check f (widen le ∘ v) p ↔ check f v p := by
  induction f generalizing p with
  | mem i j => rw [check,check]; exact widen_member le _ _ p
  | eq i j => rw [check,check]; exact widen_same le _ _ p
  | neg f ih => simp only [check,ih]
  | and f g ih jh => simp only [check,ih,jh]
  | all i f ih =>
    have eq (x : SmallName κ P) :
        Matrix.add (widen le ∘ v) (widen le x) = widen le ∘ Matrix.add v x := by
      funext i
      cases i <;> rfl
    rw [check,check,Function.comp_apply]
    cases v i
    simp only [widen,ball,joint,eq,ih]

variable {U E : Type} [Fintype U] [Fintype E]

def localForces (κ μ : Cardinal.{0}) (p : P) (φ : PiTwo U E) : Prop :=
  ∀ q ≤ p, ∀ x : U → SmallName μ P, (∀ i, Local κ (x i) q) → dense q fun r =>
    ∃ y : E → SmallName μ P, (∀ j, Local κ (y j) r) ∧ check φ.body (Sum.elim x y) r

include le in
theorem local_iff (inf : ℵ₀ ≤ κ) (ccc : CCC P) (p : P) (φ : PiTwo U E) :
    localForces κ μ p φ ↔ forces κ p φ := by
  constructor
  · intro full x q qp
    obtain ⟨r,rq,b,hb,h⟩ := full q qp (widen le ∘ x) (fun _ => widen_local le _ _) q le_rfl
    choose y hy using fun j => compress inf le ccc _ r (hb j)
    refine ⟨r,rq,y,(widen_check le _ _ _).mp ?_⟩
    apply h.congr
    rintro (i|j)
    · exact same.refl _ _
    · exact hy j
  · intro yes q qp a ha r rq
    choose x hx using fun i => compress inf le ccc _ q (ha i)
    obtain ⟨s,sr,y,h⟩ := yes x r (rq.trans qp)
    refine ⟨s,sr,widen le ∘ y,fun _ => widen_local le _ _,?_⟩
    apply ((widen_check le _ _ _).mpr h).congr
    rintro (i|j)
    · exact (hx i).symm.mono (sr.trans rq)
    · exact same.refl _ _

end Continuum.SmallName
