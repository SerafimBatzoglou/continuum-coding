import OmegaAD.Least

noncomputable section
namespace OmegaAD.Tree
open Continuum Value Forcing Pattern Cardinal StationaryName Selection
variable {T : I → Ground} {e : Table} {P Q : Type} [Preorder P] [Preorder Q]
    {R : Rel P} {p : P}

def active (e : Table) (T : I → Ground) (R : Rel P) : Value P where
  atCond p := (Rel.normal R).atCond p ∧ (Sus (single R)).atCond p ∧
    ∀ q ≤ p, ¬ receives e T R q
  down k h := ⟨Value.down _ k h.1,Value.down _ k h.2.1,fun _ l => h.2.2 _ (l.trans k)⟩
  regular h := by
    refine ⟨(Rel.normal R).regular ?_,(Sus (single R)).regular ?_,?_⟩
    · exact fun q k => (h q k).imp fun _ u => ⟨u.1,u.2.1⟩
    · exact fun q k => (h q k).imp fun _ u => ⟨u.1,u.2.2.1⟩
    · rintro q k ⟨D,w,⟨g⟩⟩
      obtain ⟨r,l,u⟩ := h q k
      exact u.2.2 r le_rfl ⟨D,w,⟨g.down l⟩⟩

def work (e : Table) (T : I → Ground) (R : Rel P) : Rel P :=
  fun a x b y => active e T R ⊓ R a x b y

theorem active_typed (h : (active e T R).atCond p) {a x b y}
    (u : (R a x b y).atCond p) : a < b ∧ Label a x ∧ Label b y := by
  have k : (Rel.typed R).atCond p := h.1.1
  simp only [Rel.typed, all_at, imp_at] at k
  exact k a x b y p le_rfl u

theorem active_linear (h : (active e T R).atCond p) {a x b y c z} (ab : a < b)
    (u : (R a x c z).atCond p) (v : (R b y c z).atCond p) : (R a x b y).atCond p := by
  have k : (Rel.linear R).atCond p := h.1.2.2.1
  simp only [Rel.linear, all_at, inf_at, imp_at] at k
  exact (k a x b y c z p le_rfl ⟨u,v⟩).1 p le_rfl ab

theorem sparse_of (π : Projection Q P)
    (no : ∀ q : Q, (active e T R).atCond (π.proj q) → Chain (liftRel π R) q → False) :
    Sparse (liftRel π (work e T R)) where
  typed h := active_typed h.1 h.2
  linear ab h g := ⟨h.1,active_linear h.1 ab h.2 g.2⟩
  noChain p D m l h line := by
    obtain ⟨q,k,a,_,x,u⟩ := h p le_rfl (nat 0)
    obtain ⟨r,i,b,ab,y,v⟩ := h q k a
    have act := (line r (i.trans k) a b ab x y (m i u) v).1
    exact no r act ⟨D,m,l,h.down (i.trans k),
      fun _ j _ _ t _ _ w z => (line _ (j.trans (i.trans k)) _ _ t _ _ w z).2⟩

def ident (P : Type) [Preorder P] : Projection P P where
  proj := id
  mono _ _ h := h
  lift _ q k := ⟨q,k,le_rfl⟩

theorem work_sparse (e : Table) (T : I → Ground) (R : Rel P) : Sparse (work e T R) :=
  sparse_of (e := e) (T := T) (R := R) (ident P) (fun _ h => no_ground h.2.1)

theorem work_product (as61 : AS61) (cp : ClosurePoints ℵ₁ P) (pr : Protected e T P)
    (R : Rel P) (D : Roots T) (ok : source e D.support) :
    Sparse (liftRel (first P D.Cond) (work e T R)) := by
  apply sparse_of
  rintro ⟨p,z⟩ h c
  obtain ⟨q,k,r⟩ := least as61 cp pr ok h.1 h.2.1 c
  exact h.2.2 q k r

theorem allowed_first {x : Piece} {q : Q} :
    Allowed (liftRel (first P Q) R) (p,q) x ↔ Allowed R p x := by
  constructor
  · exact fun h a b n i j r k => h a b n i j (r,q) ⟨k,le_rfl⟩
  · exact fun h a b n i j r k => h a b n i j r.1 k.1

end OmegaAD.Tree
