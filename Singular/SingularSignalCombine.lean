import SingularSignalExtend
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

namespace Board
variable {p q r : Board L} {x y : I} {a b : H₁}

variable {J : Type} {g : J → Board L}

theorem joint (g : J → Board L) (dir : Directed (· ≥ ·) g) :
    ∃ m : I → H₁ → ℕ, ∃ t : H₁ → Row, ∀ i,
      (∀ x ∈ (g i).s, ∀ a ∈ (g i).d, m x a = (g i).node x a) ∧
      (∀ a ∈ (g i).d, t a = (g i).bits a) := by
  classical
  have ex (x : I) (a : H₁) : ∃ n, ∀ i, x ∈ (g i).s → a ∈ (g i).d →
      n = (g i).node x a := by
    by_cases h : ∃ i, x ∈ (g i).s ∧ a ∈ (g i).d
    · obtain ⟨i,d,k⟩ := h
      refine ⟨(g i).node x a,?_⟩
      intro j l b
      obtain ⟨z,u,v⟩ := dir i j
      exact (Ext.prior u x d a k).symm.trans (Ext.prior v x l a b)
    exact ⟨0,fun i u v => (h ⟨i,u,v⟩).elim⟩
  have fx (a : H₁) : ∃ t, ∀ i, a ∈ (g i).d → t = (g i).bits a := by
    by_cases h : ∃ i, a ∈ (g i).d
    · obtain ⟨i,d⟩ := h
      refine ⟨(g i).bits a,?_⟩
      intro j l
      obtain ⟨z,u,v⟩ := dir i j
      exact (Ext.same u a d).symm.trans (Ext.same v a l)
    exact ⟨fun _ _ => false,fun i u => (h ⟨i,u⟩).elim⟩
  choose m w using ex
  choose t u using fx
  exact ⟨m,t,fun i => ⟨fun x h a r => w x a i h r,fun a => u a i⟩⟩

theorem combine [Nonempty J] [Countable J] (g : J → Board L)
    (dir : Directed (· ≥ ·) g) {z : P} (base : ∀ i, z ≤ (g i).base) :
    ∃ q : Board L, q.base = z ∧ (∀ i, q ≤ g i) ∧ q.s = ⋃ i, (g i).s := by
  classical
  obtain ⟨m,t,u⟩ := joint g dir
  let s := ⋃ i, (g i).s
  let d := ⋃ i, (g i).d
  have si (i : J) : (g i).s ⊆ s := subset_iUnion (fun j => (g j).s) i
  have di (i : J) : (g i).d ⊆ d := subset_iUnion (fun j => (g j).d) i
  have low : IsLowerSet d := by
    intro a b e h
    obtain ⟨i,v⟩ := mem_iUnion.mp h
    exact di i ((g i).lower e v)
  obtain ⟨i₀⟩ := ‹Nonempty J›
  obtain ⟨q,c,j,h,w,b⟩ := assemble (L := L) z s d m t
    ((g i₀).active.mono (si i₀)) (countable_iUnion fun i => (g i).tiny)
    (countable_iUnion fun i => (g i).short) low (by
      intro x e y k a l eq r ra
      obtain ⟨i,ei⟩ := mem_iUnion.mp e
      obtain ⟨j,kj⟩ := mem_iUnion.mp k
      obtain ⟨v,lv⟩ := mem_iUnion.mp l
      obtain ⟨o,f,o'⟩ := dir i j
      obtain ⟨p,h,h'⟩ := dir o v
      have ex := Ext.more h (Ext.more f ei)
      have ky := Ext.more h (Ext.more o' kj)
      have la := Ext.longer h' lv
      have lr := (g p).lower ra la
      rw [(u p).1 _ ex _ la,(u p).1 _ ky _ la] at eq
      rw [(u p).1 _ ex _ lr,(u p).1 _ ky _ lr]
      exact (g p).trace x ex y ky a la eq r ra)
  have prior (i : J) (x : I) (e : x ∈ (g i).s) (a : H₁) (l : a ∈ (g i).d) :
      q.node x a = (g i).node x a := (w x (si i e) a (di i l)).trans ((u i).1 x e a l)
  have bits (i : J) (a : H₁) (l : a ∈ (g i).d) : q.bits a = (g i).bits a :=
    (b a (di i l)).trans ((u i).2 a l)
  refine ⟨q,c,?_,j⟩
  intro i
  refine ⟨c.le.trans (base i),(si i).trans j.ge,(di i).trans h.ge,prior i,bits i,?_,?_⟩
  · intro x e a l
    obtain ⟨v,r⟩ := mem_iUnion.mp (show x ∈ s from j.le e)
    obtain ⟨o,f,m'⟩ := dir i v
    have ex := Ext.more m' r
    obtain ⟨y,k,g'⟩ := Ext.onto f x ex a l
    exact ⟨y,k,(prior o x ex a (Ext.longer f l)).trans g'⟩
  intro a l r v e k
  obtain ⟨y,a'⟩ := mem_iUnion.mp (show a ∈ d from h.le l)
  obtain ⟨o,f,m'⟩ := dir i y
  have la := Ext.longer m' a'
  have eq : q.atRow a v = (g o).atRow a v := by
    unfold atRow
    rw [bits o a la,show (fun i => q.node (v i) a) = (fun i => (g o).node (v i) a)
      from funext fun i => prior o _ (Ext.more f (e i)) a la]
  rw [eq,c]
  exact Value.down _ (base o) (Ext.commit f a la r v e k)

theorem closed [Nonempty I] (cl : SingularProduct.Through ℵ₀ P) :
    SingularProduct.Through ℵ₀ (Board L) := by
  intro J g sz dir
  have : Countable J := mk_le_aleph0_iff.mp sz
  obtain ⟨z,k⟩ := cl (fun i => (g i).base) sz (by
    intro i j
    obtain ⟨o,l,r⟩ := dir i j
    exact ⟨o,Ext.first l,Ext.first r⟩)
  cases isEmpty_or_nonempty J with
  | inl _ => exact ⟨start z (Classical.arbitrary I),fun i => isEmptyElim i⟩
  | inr _ =>
    obtain ⟨q,_,h,_⟩ := combine g dir k
    exact ⟨q,h⟩

end Board
end Singular.Signal
end
