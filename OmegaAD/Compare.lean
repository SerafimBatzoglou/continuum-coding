import OmegaAD.Copies

noncomputable section
namespace OmegaAD.Tree
open Continuum Value StationaryName Cardinal Logic Pattern
variable {P : Type} [Preorder P] {T : I → Ground} {p q : P} {n : ℕ} {e : Table}
    {R : Product P n} {D : Roots T} {f : Paint}

namespace Diagram
variable (G : Diagram D R p)

include G

theorem forbid_special (cp : ClosurePoints ℵ₁ P) (pr : Protected e T P)
    (s : source e D.support) (c : Color P n) (k : q ≤ p) :
    ¬(special R c).atCond q := by
  intro bad
  let A (m : ℕ) (a : I) (x : D.Tuple) (r : P) :=
    ∃ u, G.rel a x u r ∧ (c a u m).atCond r
  have d (m : ℕ) : Persistent (A m) := by
    rintro a x t r l ⟨u,i,w⟩
    exact ⟨u,G.down l i,Value.down _ l w⟩
  have h : High (fun a x r => ∃ m, A m a x r) q := by
    intro t l b
    obtain ⟨r,i,a,ba,x,u,w⟩ := G.high t (l.trans k) b
    have z := (imp_at ..).mp ((all_at ..).mp ((all_at ..).mp bad.1 a) u) r (i.trans l)
      (G.valid w).2
    obtain ⟨r',g,m,j⟩ := (some_at ..).mp z r le_rfl
    exact ⟨r',g.trans i,a,ba,x,m,u,G.down g w,j⟩
  obtain ⟨t,l,m,g⟩ := high_color cp d h
  obtain ⟨r,i,a,b,ab,x,y,⟨u,L,cx⟩,⟨v,M,cy⟩,z⟩ :=
    pr D s true t (A m) (d m) (by rintro _ _ _ ⟨_,w,_⟩; exact (G.valid w).1) g
  have ed := (G.order ab L M).mpr (z.mpr rfl)
  have h' := bad.2
  simp only [all_at] at h'
  exact h' a u b v m r (i.trans l) ⟨ed,cx,cy⟩

theorem forbid_sus (cp : ClosurePoints ℵ₁ P) (paint : Paints e T f)
    (s : ¬source e D.support) (k : q ≤ p) : ¬(Sus R).atCond q := by
  intro bad
  obtain ⟨c,hc⟩ := painted paint D s
  let A (m : ℕ) (a : I) (u : Vec ℕ n) (r : P) :=
    ∃ x, G.rel a x u r ∧ c a x = m
  have d (m : ℕ) : Persistent (A m) := by
    rintro a x t r l ⟨u,i,w⟩
    exact ⟨u,G.down l i,w⟩
  have h : High (fun a u r => ∃ m, A m a u r) q := by
    intro t l b
    obtain ⟨r,i,a,ba,x,u,w⟩ := G.high t (l.trans k) b
    exact ⟨r,i,a,ba,u,_,x,w,rfl⟩
  obtain ⟨t,l,m,g⟩ := high_color cp d h
  obtain ⟨_,_,a,b,ab,u,v,⟨x,L,cx⟩,⟨y,M,cy⟩,z⟩ :=
    meet_of_sus bad true t l (A m) (d m)
      (by rintro _ _ _ ⟨_,w,_⟩; exact (G.valid w).2) g
  exact hc _ _ _ _ ((G.order ab L M).mp z) (cx.trans cy.symm)

theorem tag_iff (cp : ClosurePoints ℵ₁ P) (pr : Protected e T P) (paint : Paints e T f)
    (b : Value P) (c : Color P n)
    (left : b.atCond p → (Sus R).atCond p)
    (right : ∀ q ≤ p, (bᶜ).atCond q → (special R c).atCond q) :
    b.atCond p ↔ source e D.support := by
  constructor
  · intro h
    exact of_not_not fun s => G.forbid_sus cp paint s le_rfl (left h)
  · intro s
    apply b.regular
    intro q k
    obtain ⟨r,l,x|y⟩ := casesAt b q
    · exact ⟨r,l,x⟩
    · exact (G.forbid_special cp pr s c (l.trans k) (right r (l.trans k) y)).elim

end Diagram
end OmegaAD.Tree
