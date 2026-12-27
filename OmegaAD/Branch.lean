import OmegaAD.Finds

/-! Relative chain witnesses and the exact restriction of a product of
cones above a condition. -/
noncomputable section
namespace OmegaAD.Tree
open Continuum Value Pattern Logic BooleanTest
variable {P Q : Type} [Preorder P] [Preorder Q] {p q : P} {R : Rel P}

def liftRel (π : Projection Q P) (R : Rel P) : Rel Q :=
  fun a i b j => pull π (R a i b j)

def first (P Q : Type) [Preorder P] [Preorder Q] : Projection (P × Q) P where
  proj := Prod.fst
  mono _ _ h := h.1
  lift z q h := ⟨(q,z.2),⟨h,le_rfl⟩,le_rfl⟩

structure Chain (R : Rel P) (p : P) where
  A : I → ℕ → P → Prop
  persist : Persistent A
  legal : ∀ a x q, A a x q → Label a x
  unbd : High A p
  line : ∀ q ≤ p, ∀ a b, a < b → ∀ x y, A a x q → A b y q → (R a x b y).atCond q

def Chain.down (h : Chain R p) (k : q ≤ p) : Chain R q :=
  ⟨h.A,h.persist,h.legal,h.unbd.down k,fun _ l => h.line _ (l.trans k)⟩

theorem no_ground (sus : (Sus (single R)).atCond p) (h : Chain R p) : False := by
  let D := fun a (x : Vec ℕ 1) => h.A a (x 0)
  have d : Persistent D := fun _ _ _ _ k => h.persist k
  have leg : ∀ a x q, D a x q → Labels a x := by
    intro a x q hx i
    obtain rfl := Subsingleton.elim i 0
    exact h.legal _ _ _ hx
  have high : High D p := by
    intro q k i
    obtain ⟨r,l,a,ia,x,u⟩ := h.unbd q k i
    exact ⟨r,l,a,ia,fun _ => x,u⟩
  obtain ⟨q,l,a,b,ab,x,y,u,v,t⟩ := meet_of_sus sus false p le_rfl D d leg high
  exact t q le_rfl (h.line q l a b ab _ _ u v)

namespace Roots
variable {T : I → Ground} {D : Roots T}

def reroot (z : D.Cond) : Roots T where
  X := D.X
  small := D.small
  live := D.live
  tree := D.tree
  height := z.level
  root := z.tuple
  legal i := ((T _).typed (z.belongs i)).2.2
  distinct := by
    intro x y h
    obtain ⟨e,f⟩ := Prod.mk.inj h
    apply D.distinct
    apply Prod.ext e
    have u := z.belongs x
    rw [e,f] at u
    exact (T _).unique u (z.belongs y)

def old (z : D.Cond) (u : (reroot z).Cond) : D.Cond :=
  ⟨u.level,u.tuple,D.nodes_of_edge z.belongs u.belongs⟩

theorem old_le (z : D.Cond) (u : (reroot z).Cond) : old z u ≤ z := Or.inr u.belongs

theorem old_mono (z : D.Cond) {u v : (reroot z).Cond} (h : u ≤ v) :
    old z u ≤ old z v := by
  rcases h with rfl|h
  · exact le_rfl
  · exact Or.inr h

theorem old_lift (z : D.Cond) {u : (reroot z).Cond} {v : D.Cond} (h : v ≤ old z u) :
    ∃ w ≤ u, old z w = v := by
  rcases h with rfl|h
  · exact ⟨u,le_rfl,rfl⟩
  · exact ⟨⟨v.level,v.tuple,D.trans u.belongs h⟩,Or.inr h,rfl⟩

/-- The full product, below p on the left, forces an unbounded chain.
No product condition remains fixed. -/
structure AllBranch (D : Roots T) (R : Rel P) (p : P) where
  A : I → ℕ → P × D.Cond → Prop
  persist : Persistent A
  legal : ∀ a x q, A a x q → Label a x
  unbd : ∀ d, High A (p,d)
  line : ∀ q : P × D.Cond, q.1 ≤ p → ∀ a b, a < b → ∀ x y, A a x q → A b y q →
    (R a x b y).atCond q.1

def localize {z : D.Cond} (h : Chain (liftRel (first P D.Cond) R) (p,z)) :
    AllBranch (reroot z) R p where
  A a x q := h.A a x (q.1,old z q.2)
  persist := fun _ _ _ _ k => h.persist ⟨k.1,old_mono z k.2⟩
  legal _ _ _ := h.legal _ _ _
  unbd := by
    intro d q k a
    obtain ⟨r,l,b,ab,y,u⟩ := h.unbd (q.1,old z q.2) ⟨k.1,old_le ..⟩ a
    obtain ⟨v,m,e⟩ := old_lift z l.2
    exact ⟨(r.1,v),⟨l.1,m⟩,b,ab,y,by change h.A b y (r.1,old z v); rw [e]; exact u⟩
  line := fun q k => h.line (q.1,old z q.2) ⟨k,old_le ..⟩

end Roots
end OmegaAD.Tree
