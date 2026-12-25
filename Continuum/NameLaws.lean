module

public import Continuum.NameEquality

/-! # Stability, regularity and substitution for every bounded formula -/

@[expose] public section
namespace Continuum.SmallName
open Cardinal Language

variable {κ : Cardinal.{0}} {P R : Type}

variable [Preorder P] {α : Type} {p q : P} {v w : α → SmallName κ P} {f : Matrix α}

theorem check.mono (h : check f v p) (le : q ≤ p) : check f v q := by
  induction f with
  | mem => rw [check] at h ⊢; exact h.mono le
  | eq => rw [check] at h ⊢; exact h.mono le
  | neg => rw [check] at h ⊢; exact fun r rq => h _ (rq.trans le)
  | and _ _ ih jh =>
    rw [check] at h ⊢
    exact ⟨ih h.1,jh h.2⟩
  | all i =>
    rw [check] at h ⊢
    cases e : v i
    simp only [e,ball] at h
    simp only [ball]
    exact fun j r rq => h j r (rq.trans le)

theorem check.regular (h : dense p (check f v)) : check f v p := by
  induction f generalizing p with
  | mem i j =>
    simp only [dense,check] at h ⊢
    cases e : v j
    simp only [e,member] at h
    simp only [member]
    intro q qp
    obtain ⟨r,rq,d⟩ := h q qp
    obtain ⟨s,sr,yes⟩ := d r le_rfl
    exact ⟨s,sr.trans rq,yes⟩
  | eq =>
    simp only [dense,check] at h ⊢
    exact same.regular h
  | neg =>
    simp only [dense,check] at h ⊢
    intro q qp yes
    obtain ⟨r,rq,no⟩ := h q qp
    exact no r le_rfl (yes.mono rq)
  | and _ _ ih jh =>
    simp only [dense,check] at h ⊢
    exact ⟨ih fun q l => (h q l).imp fun _ a => ⟨a.1,a.2.1⟩,
      jh fun q l => (h q l).imp fun _ a => ⟨a.1,a.2.2⟩⟩
  | all i f ih =>
    simp only [dense,check] at h ⊢
    cases e : v i
    simp only [e,ball] at h
    simp only [ball]
    intro j q qp qj
    apply ih
    intro r rq
    obtain ⟨s,sr,g⟩ := h r (rq.trans qp)
    exact ⟨s,sr,g j s le_rfl (sr.trans (rq.trans qj))⟩

theorem check.congr (h : check f v p) (e : ∀ i, same (v i) (w i) p) : check f w p := by
  induction f generalizing p with
  | mem i j => rw [check] at h ⊢; exact member.congr (e i) (e j) h
  | eq i j => rw [check] at h ⊢; exact ((e i).symm.trans h).trans (e j)
  | neg f ih =>
    rw [check] at h ⊢
    exact fun q qp yes => h q qp (ih yes (fun i => (e i).symm.mono qp))
  | and f g ih jh =>
    rw [check] at h ⊢
    exact ⟨ih h.1 e,jh h.2 e⟩
  | all i f ih =>
    rw [check] at h ⊢
    have eq := e i
    cases hv : v i
    cases hw : w i
    rw [hv,hw,same] at eq
    rw [hv,ball] at h
    rw [ball]
    intro j q qp qj
    apply check.regular
    intro r rq
    obtain ⟨s,sr,k,sk,hk⟩ := eq.2 j q qp qj r rq
    have sp := sr.trans (rq.trans qp)
    refine ⟨s,sr,ih (h k s sp sk) ?_⟩
    rintro (_|l)
    · exact hk
    · exact (e l).mono sp

end Continuum.SmallName
