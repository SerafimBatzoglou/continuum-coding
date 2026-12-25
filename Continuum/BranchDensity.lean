import Continuum.LowerOrders

/-! # Counting dense branch conditions by names for their displayed prefixes -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


variable {L : I → Levels P θ ρ} {C : I → Value P} {b : I} {τ : Cardinal.{0}}

namespace Sprout
variable {a c d : Sprout L C} {U : Set (Sprout L C)}

open TableOrder.Sheet (Catalog code slot)
open Iteration.ListName (prod)
variable {μ β : Cardinal.{0}} {B : Catalog P μ β}

def Saved (B : Catalog P μ β) (inf : ℵ₀ ≤ β) (lo : θ ≤ β) (hi : ρ ≤ Order.succ β)
    (a : Sprout L C) (k : Index μ) :=
  ∀ i ∈ a.support, ∀ j ∈ Iio a.height, Same a.first
    (B k (slot inf _ (a.small.le.trans lo) i)
      (slot inf _ (Order.lt_succ_iff.mp ((Index.small a.height).trans_le hi)) j)) (a.top i j)

theorem Saved.below {inf : ℵ₀ ≤ β} {lo : θ ≤ β} {hi : ρ ≤ Order.succ β}
    {k : Index μ} (m : Saved B inf lo hi a k) (n : Saved B inf lo hi c k)
    (l : a.first ≤ c.first) (r : a.rank = c.rank) (h : a.height = c.height)
    (e : a.support = c.support) : a ≤ c := by
  refine ⟨l,r.ge,h.ge,e.ge,?_⟩
  intro b u q d _ i t z y
  have f := m b (e.ge u) i (t.trans_eq h.symm) z (y.trans d)
  have g := n b u i t z ((y.trans d).trans l)
  simp only [e,h] at f
  exact g.symm.trans f

theorem density {ν : Cardinal.{0}} (all : TableOrder.Sheet.Complete B)
    (inf : ℵ₀ ≤ β) (lo : θ ≤ β) (hi : ρ ≤ Order.succ β)
    (le : Order.succ β ≤ ν) (top : μ ≤ ν) (size : #I ≤ ν) (pow : ν ^ β = ν)
    (base : DenseSize ν P) : DenseSize ν (Sprout L C) := by
  obtain ⟨U,u,d⟩ := base
  have big := inf.trans ((Order.le_succ _).trans le)
  let A := {s : Set I // #s ≤ β}
  let F := {z : Sprout L C × Index μ // z.1.first ∈ U ∧ Saved B inf lo hi z.1 z.2}
  let key (z : F) : U × A × Index θ × Index ρ × Index μ :=
    (⟨z.val.1.first,z.property.1⟩,⟨z.val.1.support,z.val.1.small.le.trans lo⟩,
      z.val.1.rank,z.val.1.height,z.val.2)
  have sz : #A ≤ ν := Preparation.bounded big pow size
  have t := (mk_ord_toType θ).le.trans (lo.trans ((Order.le_succ _).trans le))
  have h := (mk_ord_toType ρ).le.trans (hi.trans le)
  have b := (mk_ord_toType μ).le.trans top
  have small : #(range key) ≤ ν :=
    (mk_set_le _).trans (prod big u (prod big sz (prod big t (prod big h b))))
  choose g hg using fun x : range key => x.property
  let pick (x : range key) := (g x).val.1
  refine ⟨range pick,mk_range_le.trans small,fun a => ?_⟩
  obtain ⟨p,l,k,s⟩ := code all inf (a.small.le.trans lo)
    (Order.lt_succ_iff.mp ((Index.small a.height).trans_le hi)) a.top a.first
  obtain ⟨q,v,r⟩ := d p
  let z : F := ⟨(a.move q (r.trans l),k),v,fun i m j n y w => s i m j n y (w.trans r)⟩
  let x : range key := ⟨key z,mem_range_self z⟩
  refine ⟨_,mem_range_self x,le_trans (b := z.val.1) ?_ (a.move_le q (r.trans l))⟩
  have eq : key (g x) = key z := hg x
  obtain ⟨u,e⟩ := Prod.mk.inj eq
  obtain ⟨v,e⟩ := Prod.mk.inj e
  obtain ⟨r,e⟩ := Prod.mk.inj e
  obtain ⟨t,n⟩ := Prod.mk.inj e
  exact (g x).property.2.below (n.symm ▸ z.property.2) (congrArg Subtype.val u).le r t
    (congrArg Subtype.val v)

end Sprout
end Continuum.Preparation.Batch.Grove
end
