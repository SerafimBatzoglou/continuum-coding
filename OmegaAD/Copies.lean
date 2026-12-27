import OmegaAD.Merge

/-! Club embeddings of individual factors give a cofinal system of pairs
preserving and reflecting the level order, with all root collisions removed. -/
noncomputable section
namespace OmegaAD.Tree
open Continuum Value StationaryName Cardinal Forcing Logic
variable {P : Type} [Preorder P] {T : I → Ground} {p q : P} {n : ℕ}

structure Copy (D : Roots T) (R : Rel P) (p : P) where
  club : Forcing.Name P
  closed : ClubAt club p
  graph : I → D.Tuple → ℕ → Value P
  total : ∀ {q a x}, q ≤ p → (club a).atCond q → D.nodes a x →
    ∃ r ≤ q, ∃ j, (graph a x j).atCond r
  legal : ∀ {q a x i}, q ≤ p → D.nodes a x → (graph a x i).atCond q → Label a i
  order : ∀ {q a b x y i j}, q ≤ p → a < b → D.nodes a x → D.nodes b y →
    (graph a x i).atCond q → (graph b y j).atCond q →
    ((R a i b j).atCond q ↔ D.edge a x b y)

def Copy.down {D : Roots T} {R : Rel P} (h : Copy D R p) (k : q ≤ p) :
    Copy D R q where
  club := h.club
  closed := ⟨fun i => Value.down _ k (h.closed.1 i),
    fun _ l => h.closed.2 _ (l.trans k)⟩
  graph := h.graph
  total l := h.total (l.trans k)
  legal l := h.legal (l.trans k)
  order l := h.order (l.trans k)

structure Diagram (D : Roots T) (R : Product P n) (p : P) where
  rel : I → D.Tuple → Vec ℕ n → P → Prop
  down : ∀ {r s a x u}, s ≤ r → rel a x u r → rel a x u s
  valid : ∀ {r a x u}, rel a x u r → D.nodes a x ∧ Labels a u
  high : High (fun a x r => ∃ u, rel a x u r) p
  order : ∀ {r a b x y u v}, a < b → rel a x u r → rel b y v r →
    ((R a u b v).atCond r ↔ D.edge a x b y)

namespace Bundle
variable [NeZero n] (D : Fin n → Roots T) {F : Forest P} {v : Vec I n}

def diagram (cp : ClosurePoints ℵ₁ P) (E : ∀ j, Copy (D j) (F (v j)) p) :
    Diagram (merged D) (level F v) p where
  rel a x u r := r ≤ p ∧ (merged D).nodes a x ∧
    ∀ j, ((E j).graph a (part D x j) (u j)).atCond r
  down k h := ⟨k.trans h.1,h.2.1,fun j => Value.down _ k (h.2.2 j)⟩
  valid h := ⟨h.2.1,fun j => (E j).legal h.1 (part_nodes D h.2.1 j) (h.2.2 j)⟩
  high := by
    intro q k b
    obtain ⟨r,l,a,t,m⟩ := clubs cp (c := fun j => (E j).club)
      (fun j => (E j).closed) k (max b (merged D).height)
    obtain ⟨ba,h⟩ := max_lt_iff.mp t
    obtain ⟨x,nx⟩ := (merged D).extend h
    obtain ⟨s,d,u,w⟩ := choose_fin (Y := fun _ : Fin n => ℕ)
      (D := fun j z => ((E j).graph a (part D x j) z).atCond)
      (fun _ _ _ _ g => Value.down _ g)
      (fun j _ g => (E j).total (g.trans (l.trans k)) (Value.down _ g (m j))
        (part_nodes D nx j))
    exact ⟨s,d.trans l,a,ba,x,u,d.trans (l.trans k),nx,w⟩
  order := by
    intro r a b x y u w ab e f
    rw [level,all_at,edge_iff]
    exact forall_congr' fun j => (E j).order e.1 ab (part_nodes D e.2.1 j)
      (part_nodes D f.2.1 j) (e.2.2 j) (f.2.2 j)
end Bundle
end OmegaAD.Tree
