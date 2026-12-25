module

public import Continuum.SmallName

/-! # Equality, membership and congruence for the forcing recursion -/

@[expose] public section
namespace Continuum.SmallName
open Cardinal Language

variable {κ : Cardinal.{0}} {P R : Type}

variable [Preorder P] {p q : P} {a b c : SmallName κ P}

theorem same.refl (a : SmallName κ P) (p : P) : same a a p := by
  induction a generalizing p with
  | node I h d x ih =>
    rw [same]
    have H : ∀ i, joint p (d i) fun q => dense q fun r =>
        ∃ j, r ≤ d j ∧ same (x i) (x j) r :=
      fun i _ _ le r rq => ⟨r,le_rfl,i,rq.trans le,ih i r⟩
    exact ⟨H,fun j _ _ le r rq => ⟨r,le_rfl,j,rq.trans le,ih j r⟩⟩

theorem same.symm (h : same a b p) : same b a p := by
  induction a generalizing b p with
  | node I u d x ih =>
    cases b with
    | node J v e y =>
      rw [same] at h ⊢
      constructor
      · intro j q qp qe r rq
        obtain ⟨s,sr,i,si,ok⟩ := h.2 j _ qp qe _ rq
        exact ⟨s,sr,i,si,ih i ok⟩
      · intro i q qp qd r rq
        obtain ⟨s,sr,j,sj,ok⟩ := h.1 i _ qp qd _ rq
        exact ⟨s,sr,j,sj,ih i ok⟩

theorem same.mono (h : same a b p) (le : q ≤ p) : same a b q := by
  cases a
  cases b
  rw [same] at h ⊢
  exact ⟨fun i r rq => h.1 i r (rq.trans le),fun j r rq => h.2 j r (rq.trans le)⟩

theorem same.trans (h : same a b p) (k : same b c p) : same a c p := by
  induction a generalizing b c p with
  | node I u d x ih =>
    cases b with
    | node J v e y =>
      cases c with
      | node K w f z =>
        rw [same] at h k ⊢
        constructor
        · intro i q qp qd r rq
          obtain ⟨s,sr,j,sj,ok⟩ := h.1 i _ qp qd _ rq
          obtain ⟨t,ts,l,tl,yes⟩ := k.1 j s (sr.trans (rq.trans qp)) sj s le_rfl
          exact ⟨t,ts.trans sr,l,tl,ih i (ok.mono ts) yes⟩
        · intro l q qp qf r rq
          obtain ⟨s,sr,j,sj,ok⟩ := k.2 l _ qp qf _ rq
          obtain ⟨t,ts,i,ti,yes⟩ := h.2 j s (sr.trans (rq.trans qp)) sj s le_rfl
          exact ⟨t,ts.trans sr,i,ti,ih i yes (ok.mono ts)⟩

theorem same.regular (d : dense p (same a b)) : same a b p := by
  cases a
  cases b
  rw [same]
  constructor
  · intro i q qp qi r rq
    obtain ⟨s,sr,h⟩ := d r (rq.trans qp)
    rw [same] at h
    obtain ⟨t,ts,ok⟩ := h.1 i s le_rfl (sr.trans (rq.trans qi)) s le_rfl
    exact ⟨_,ts.trans sr,ok⟩
  · intro i q qp qi r rq
    obtain ⟨s,sr,h⟩ := d r (rq.trans qp)
    rw [same] at h
    obtain ⟨t,ts,ok⟩ := h.2 i s le_rfl (sr.trans (rq.trans qi)) s le_rfl
    exact ⟨_,ts.trans sr,ok⟩

theorem member.mono (h : member a b p) (le : q ≤ p) : member a b q := by
  cases b
  rw [member] at h ⊢
  exact fun r rq => h r (rq.trans le)

theorem member.congr {a' b' : SmallName κ P}
    (ha : same a a' p) (hb : same b b' p) (h : member a b p) : member a' b' p := by
  cases b
  cases b'
  rw [same] at hb
  rw [member] at h ⊢
  intro q qp
  obtain ⟨r,rq,i,ri,ax⟩ := h q qp
  obtain ⟨s,sr,j,sj,xy⟩ := hb.1 i r (rq.trans qp) ri r le_rfl
  exact ⟨s,sr.trans rq,j,sj,((ha.symm.mono (rq.trans qp)).trans ax).mono sr |>.trans xy⟩

end Continuum.SmallName
