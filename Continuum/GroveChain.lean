import Continuum.GroveJoin

/-! # The density and relative chain condition for the named tree order -/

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

theorem thin (all : TableOrder.Sheet.Complete C)
    (inf : ℵ₀ ≤ τ) (le : θ ≤ τ) (succ : ρ = Order.succ τ)
    (high : ρ ≤ ν) (pow : ν ^ τ ≤ ν) :
    ThinDense (prior P θ ρ I) (Order.succ ν) := by
  have reg : RegularHeight ρ := succ.symm ▸
    (show RegularHeight (Order.succ τ) from
      ⟨isRegular_succ inf,inf.trans_lt (Order.lt_succ _)⟩)
  have z := (mk_ord_toType ρ).le.trans high
  refine ⟨{a | ∃ k, Saved C inf le succ a k},fun a => ?_,?_⟩
  · obtain ⟨c,l,u⟩ := save all inf le succ a
    exact ⟨c,u,l⟩
  intro J f g big
  choose k saved using fun j => show ∃ k, Saved C inf le succ (f j) k from g j
  obtain ⟨T,t,eq⟩ := TableOrder.Sheet.thin_slots inf succ (fun j => (f j).rows)
    (fun j => ((f j).small_rows inf le succ).trans_lt ((Order.lt_succ τ).trans_eq succ.symm))
    (fun j => ((f j).height,k j)) (prod (reg.unct.le.trans high) z z)
    pow high (Order.succ_le_iff.mp big)
  refine ⟨T,Order.succ_le_iff.mpr t,?_⟩
  intro i m j n
  obtain ⟨e,r⟩ := eq i m j n
  obtain ⟨h,u⟩ := Prod.mk.inj e
  exact join reg h (fun p => (saved i).same (u.symm ▸ saved j) h r)

theorem Saved.below {k : Index ρ} (s : Saved C inf le succ a k) (t : Saved C inf le succ c k)
    (ht : a.height = c.height) (eq : a.support = c.support) (l : a.first ≤ c.first) : a ≤ c := by
  have m := s.same t ht (by
    intro b _
    simp only [row,rows,eq]) le_rfl l
  refine ⟨l,ht.ge,eq.ge,fun b u => ?_⟩
  rw [← ht]
  exact (m b ⟨eq.ge u,u⟩).symm

theorem density (all : TableOrder.Sheet.Complete C)
    (inf : ℵ₀ ≤ τ) (le : θ ≤ τ) (succ : ρ = Order.succ τ)
    (high : ρ ≤ ν) (size : #I ≤ ν) (pow : ν ^ τ = ν)
    (base : DenseSize ν P) : DenseSize ν (Stage P θ ρ I) := by
  obtain ⟨U,u,d⟩ := base
  have hi := (inf.trans ((Order.le_succ τ).trans_eq succ.symm)).trans high
  let A := {s : Set I // #s ≤ τ}
  let F := {z : Stage P θ ρ I × Index ρ // z.1.first ∈ U ∧ Saved C inf le succ z.1 z.2}
  let key (z : F) : U × A × Index ρ × Index ρ :=
    (⟨z.val.1.first,z.property.1⟩,⟨z.val.1.support,few succ z.val.1.small⟩,
      z.val.1.height,z.val.2)
  have sz : #A ≤ ν := Preparation.bounded hi pow size
  have b := (mk_ord_toType ρ).le.trans high
  have small : #(range key) ≤ ν :=
    (mk_set_le _).trans (prod hi u (prod hi sz (prod hi b b)))
  choose g hg using fun x : range key => x.property
  let pick (x : range key) := (g x).val.1
  refine ⟨range pick,mk_range_le.trans small,fun a => ?_⟩
  obtain ⟨c,l,k,s⟩ := save all inf le succ a
  obtain ⟨p,v,r⟩ := d c.first
  let z : F := ⟨(c.move p r,k),v,s.move r⟩
  let x : range key := ⟨key z,mem_range_self z⟩
  refine ⟨_,mem_range_self x,le_trans (b := z.val.1) ?_ ((c.move_le p r).trans l)⟩
  have eq : key (g x) = key z := hg x
  obtain ⟨u,e⟩ := Prod.mk.inj eq
  obtain ⟨v,e⟩ := Prod.mk.inj e
  obtain ⟨t,n⟩ := Prod.mk.inj e
  exact (g x).property.2.below (n.symm ▸ z.property.2) t (congrArg Subtype.val v)
    (congrArg Subtype.val u).le

end Stage
end Continuum.Preparation.Batch.Grove
end
