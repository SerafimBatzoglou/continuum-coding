import Continuum.GroveOrder

/-! # Joining named tree conditions over an arbitrary common first condition -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}

variable {B : Levels P θ ρ} {R : Index ρ → P → Prop}

open scoped Classical


namespace Stage
open TableOrder.Sheet (Catalog slot few code)
open Iteration.ListName (prod)
variable {a c : Stage P θ ρ I} {τ ν : Cardinal.{0}} {C : Catalog P ρ τ}
    {inf : ℵ₀ ≤ τ} {le : θ ≤ τ} {succ : ρ = Order.succ τ}

theorem equal_bits (e : ∀ b, Agree p i (T b) (U b)) : Equal p i T U :=
  .of_entries (fun b => (Through.entry p i T b).change (e b))
    (fun b => (Through.entry p i U b).change (e b).symm)

theorem join (reg : RegularHeight ρ) (ht : a.height = c.height)
    (eq : ∀ p ≤ a.first, p ≤ c.first → ∀ b ∈ a.support ∩ c.support,
      Equal p a.height (a.top b) (c.top b)) : (prior P θ ρ I).JoinOver a c := by
  intro p l k
  let T b := if b ∈ a.support then a.top b else c.top b
  have sz := (mk_union_le a.support c.support).trans_lt
    (add_lt_of_lt reg.unct.le a.small c.small)
  have good (b) (m : b ∈ a.support ∪ c.support) : Good p a.height (T b) := by
    by_cases d : b ∈ a.support
    · rw [show T b = a.top b from ite_eq_left d]
      exact (a.good b d).down l
    rw [show T b = c.top b from ite_eq_right d,ht]
    exact (c.good b (m.resolve_left d)).down k
  let z : Stage P θ ρ I := ⟨p,a.height,_,sz,T,good⟩
  refine ⟨z,⟨l,le_rfl,subset_union_left,?_⟩,⟨k,ht.ge,subset_union_right,?_⟩,le_rfl⟩
  · intro b m
    change Equal p a.height _ (T b)
    rw [show T b = a.top b from ite_eq_left m]
    exact fun _ _ _ => Iff.rfl
  · intro b m
    change Equal p c.height _ (T b)
    by_cases d : b ∈ a.support
    · rw [show T b = a.top b from ite_eq_left d,← ht]
      exact (eq p l k b ⟨d,m⟩).symm
    rw [show T b = c.top b from ite_eq_right d]
    exact fun _ _ _ => Iff.rfl

def rows (a : Stage P θ ρ I) := a.support ×ˢ (univ : Set (Index θ))

theorem small_rows (inf : ℵ₀ ≤ τ) (le : θ ≤ τ) (succ : ρ = Order.succ τ)
    (a : Stage P θ ρ I) : #(a.rows) ≤ τ := by
  unfold rows
  rw [mk_congr (Equiv.Set.prod _ _)]
  refine prod inf (few succ a.small) ?_
  rw [mk_univ]
  exact (mk_ord_toType _).le.trans le

def row (inf : ℵ₀ ≤ τ) (le : θ ≤ τ) (succ : ρ = Order.succ τ)
    (a : Stage P θ ρ I) := slot inf _ (small_rows inf le succ a)

def Saved (C : Catalog P ρ τ) (inf : ℵ₀ ≤ τ) (le : θ ≤ τ) (succ : ρ = Order.succ τ)
    (a : Stage P θ ρ I) (k : Index ρ) :=
  ∀ z ∈ a.rows, ∀ j < a.height, Same a.first
    (C k (row inf le succ a z) (slot inf _ (few succ (Index.small a.height)) j))
    (a.top z.1 z.2 j)

theorem save (all : TableOrder.Sheet.Complete C) (inf : ℵ₀ ≤ τ) (le : θ ≤ τ) (succ : ρ = Order.succ τ)
    (a : Stage P θ ρ I) : ∃ c ≤ a, ∃ k, Saved C inf le succ c k := by
  obtain ⟨p,l,k,m⟩ := code all inf (small_rows inf le succ a) (few succ (Index.small a.height))
    (fun z => a.top z.1 z.2) a.first
  exact ⟨_,a.move_le p l,k,m⟩



theorem Saved.same {k : Index ρ} (s : Saved C inf le succ a k)
    (t : Saved C inf le succ c k) (ht : a.height = c.height)
    (onRoot : ∀ z ∈ a.rows ∩ c.rows, row inf le succ a z = row inf le succ c z)
    (l : p ≤ a.first) (d : p ≤ c.first) (b : I) (m : b ∈ a.support ∩ c.support) :
    Equal p a.height (a.top b) (c.top b) := by
  apply equal_bits
  intro x i u q e
  have z : (b,x) ∈ a.rows ∩ c.rows :=
    ⟨⟨m.1,mem_univ _⟩,⟨m.2,mem_univ _⟩⟩
  have f := s _ z.1 i u q (e.trans l)
  have g := t _ z.2 i (u.trans_eq ht) q (e.trans d)
  simp only [onRoot _ z,ht] at f
  exact f.symm.trans g

theorem Saved.move {k : Index ρ} (s : Saved C inf le succ a k) (l : p ≤ a.first) :
    Saved C inf le succ (a.move p l) k := fun z m j d q e => s z m j d q (e.trans l)

end Stage
end Continuum.Preparation.Batch.Grove
end
