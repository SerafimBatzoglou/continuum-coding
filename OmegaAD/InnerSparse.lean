import OmegaAD.Applicability

/-! In a prefix there is no name for a cofinal system forced by an
auxiliary condition to be linearly ordered in the active tree.
Indexing by auxiliary conditions avoids a separate quantifier over
names in an enlarged language. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Value Set OmegaAD.Tree OmegaAD.Selection
variable {P Q : Type} [Preorder P] [Preorder Q] {e : Table} {T : I → Ground}
  {R : Rel P} {A : Value P} {p : P} {u : Q}

structure NamedLine (R : Rel P) (p : P) (u : Q) (f : I → ℕ → Q → Value P) : Prop where
  down : ∀ r ≤ p, ∀ z w : Q, w ≤ z → ∀ a x, (f a x z).atCond r → (f a x w).atCond r
  labels : ∀ r ≤ p, ∀ z a x, (f a x z).atCond r → Tree.Label a x
  high : ∀ z ≤ u, ∀ i : I, ∀ r ≤ p, ∃ s ≤ r, ∃ w ≤ z, ∃ a > i, ∃ x, (f a x w).atCond s
  line : ∀ r ≤ p, ∀ z ≤ u, ∀ a b, a < b → ∀ x y, (f a x z).atCond r →
    (f b y z).atCond r → (R a x b y).atCond r

def InnerSparse (A : Value P) (R : Rel P) (Q : Type) [Preorder Q] :=
  ∀ p, A.atCond p → ∀ u : Q, ∀ f, ¬NamedLine R p u f

theorem inner {f : I → ℕ → Q → Value P} (h : NamedLine R p u f)
    (act : A.atCond p) : Nonempty (Chain (liftRel (first P Q) (guard A R)) (p,u)) := by
  let D (a : I) (x : ℕ) (r : P × Q) := r.1 ≤ p ∧ (f a x r.2).atCond r.1
  refine ⟨Chain.mk D ?_ (fun a x r k => h.labels r.1 k.1 r.2 a x k.2) ?_ ?_⟩
  · intro a x q r l m
    exact ⟨l.1.trans m.1,h.down _ (l.1.trans m.1) _ _ l.2 a x (Value.down _ l.1 m.2)⟩
  · intro r k i
    obtain ⟨s,l,w,t,a,j,x,y⟩ := h.high r.2 k.2 i r.1 k.1
    exact ⟨(s,w),⟨l,t⟩,a,j,x,l.trans k.1,y⟩
  · intro q k a b j x y m n
    exact ⟨Value.down _ k.1 act,h.line _ k.1 _ k.2 a b j x y m.2 n.2⟩

theorem innerSparse (s : Sparse (liftRel (first P Q) (guard A R))) :
    InnerSparse A R Q := by
  intro p h u f m
  obtain ⟨w⟩ := inner m h
  exact s.noChain _ w.A w.persist w.legal w.unbd w.line

theorem Applicable.inner (h : Applicable e T A R) :
    InnerSparse A R Unit ∧ ∀ D : Roots T, source e D.support → InnerSparse A R D.Cond := by
  refine ⟨?_,fun D k => innerSparse (h.products D k)⟩
  intro p m u f w
  obtain ⟨g⟩ := CS.inner w m
  let H (a : I) (x : ℕ) (q : P) := g.A a x (q,u)
  have mH : Persistent H := fun _ _ q r k => g.persist (show (r,u) ≤ (q,u) from ⟨k,le_rfl⟩)
  refine h.single.noChain p H mH (fun a x q => g.legal a x (q,u)) ?_ ?_
  · intro q k i
    obtain ⟨⟨s,v⟩,l,a,t,x,n⟩ := g.unbd (q,u) ⟨k,le_rfl⟩ i
    cases Subsingleton.elim v u
    exact ⟨s,l.1,a,t,x,n⟩
  exact fun q k a b l x y r z => g.line (q,u) ⟨k,le_rfl⟩ a b l x y r z

end OmegaAD.CS
