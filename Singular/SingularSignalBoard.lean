import SingularSignalListed
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal
open Continuum Cardinal Value Set
local notation "Ix" => Continuum.Index
variable {P R I : Type} [Preorder P] [Preorder R] {π : Projection R P}
    {r : R} {p : P} {ρ : Cardinal.{0}}

local notation "H₁" => Continuum.Index ℵ₁

open BooleanTest (lit)
variable {L : (Fin 4 → I) → ℕ → Value P}

abbrev Row := (Fin 4 → ℕ) → ℕ → Bool
abbrev Data (I P : Type) [Preorder P] := (Fin 4 → I) → ℕ → Value P

/-- The decided heights form a countable lower set. Fresh separations
can be made at any later height, so an injectivity requirement at an
old last height is unnecessary. -/
structure Board (L : Data I P) where
  base : P
  s : Set I
  d : Set H₁
  node : I → H₁ → ℕ
  bits : H₁ → Row
  active : s.Nonempty
  tiny : s.Countable
  short : d.Countable
  lower : IsLowerSet d
  empty : ∀ x a, (x ∉ s ∨ a ∉ d) → node x a = 0
  off : ∀ a, a ∉ d → bits a = fun _ _ => false
  trace : ∀ x ∈ s, ∀ y ∈ s, ∀ b ∈ d, node x b = node y b →
    ∀ a ≤ b, node x a = node y a

namespace Board
variable {p q r : Board L}

def atRow (p : Board L) (a : H₁) (v : Fin 4 → I) : ℕ → Bool :=
  p.bits a (fun j => p.node (v j) a)

structure Ext (q p : Board L) : Prop where
  first : q.base ≤ p.base
  more : p.s ⊆ q.s
  longer : p.d ⊆ q.d
  prior : ∀ x ∈ p.s, ∀ a ∈ p.d, q.node x a = p.node x a
  same : ∀ a ∈ p.d, q.bits a = p.bits a
  onto : ∀ x ∈ q.s, ∀ a ∈ p.d, ∃ y ∈ p.s, q.node x a = p.node y a
  commit : ∀ a ∈ q.d, a ∉ p.d → ∀ v : Fin 4 → I, (∀ i, v i ∈ p.s) →
    ∀ k, (lit (L v k) (q.atRow a v k)).atCond q.base

theorem Ext.read (h : Ext q p) {a} (ha : a ∈ p.d)
    {v : Fin 4 → I} (hv : ∀ i, v i ∈ p.s) : q.atRow a v = p.atRow a v := by
  unfold atRow
  rw [h.same a ha,show (fun i => q.node (v i) a) = (fun i => p.node (v i) a)
    from funext fun i => h.prior _ (hv i) a ha]

theorem Ext.trans (h : Ext r q) (g : Ext q p) : Ext r p := by
  refine ⟨h.first.trans g.first,g.more.trans h.more,g.longer.trans h.longer,
    fun x u a d => (h.prior _ (g.more u) _ (g.longer d)).trans (g.prior x u a d),
    fun a d => (h.same a (g.longer d)).trans (g.same a d),?_,?_⟩
  · intro x u a d
    obtain ⟨y,v,e⟩ := h.onto x u a (g.longer d)
    obtain ⟨z,w,j⟩ := g.onto y v a d
    exact ⟨z,w,e.trans j⟩
  intro a d f v hv k
  by_cases b : a ∈ q.d
  · rw [h.read b (fun i => g.more (hv i))]
    exact Value.down _ h.first (g.commit a b f v hv k)
  exact h.commit a d b v (fun i => g.more (hv i)) k

instance : Preorder (Board L) where
  le := Ext
  le_refl p := ⟨le_rfl,Subset.rfl,Subset.rfl,fun _ _ _ _ => rfl,fun _ _ => rfl,
    fun x u _ _ => ⟨x,u,rfl⟩,fun _ d f => (f d).elim⟩
  le_trans _ _ _ := Ext.trans

def start (p : P) (i : I) : Board L where
  base := p
  s := {i}
  d := ∅
  node _ _ := 0
  bits _ _ _ := false
  active := ⟨i,rfl⟩
  tiny := countable_singleton _
  short := countable_empty
  lower := fun _ _ _ h => h.elim
  empty _ _ _ := rfl
  off _ _ := rfl
  trace _ _ _ _ _ _ _ _ _ := rfl

def head (L : Data I P) : Projection (Board L) P where
  proj := Board.base
  mono := fun _ _ h => Ext.first h
  lift p t l := ⟨{p with base := t},⟨l,Subset.rfl,Subset.rfl,
    fun _ _ _ _ => rfl,fun _ _ => rfl,fun x u _ _ => ⟨x,u,rfl⟩,
    fun _ d f => (f d).elim⟩,le_rfl⟩

instance [Nonempty I] [Nonempty P] : Nonempty (Board L) :=
  ⟨start (Classical.arbitrary P) (Classical.arbitrary I)⟩

end Board
end Singular.Signal
end
