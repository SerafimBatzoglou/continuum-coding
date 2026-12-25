import Continuum.SheetThinning

/-! # A bound on the density of the order with named entries and visits -/

noncomputable section
namespace Continuum.Preparation.Batch.TableOrder
open Cardinal Set Value BooleanTest StationaryName
open BooleanTest.Game (pick_at left_at right_at)
open Iteration.Final (Same)
open FiniteHeight.Values (Jech615)
variable {P : Type} [Preorder P] [Nonempty P] {κ μ : Cardinal.{0}}
    {E : Books κ μ P} {D : Address κ μ → Value P} {p q r : P}
    {h i j : Index κ} {b : Address κ μ} {x y : Bool} {S : Set (Address κ μ)}


namespace Sheet
variable {a c : Sheet E D}


open scoped Classical
variable {τ ν : Cardinal.{0}} {I J : Type}

variable {B : Catalog P κ τ} {inf : ℵ₀ ≤ τ} {succ : κ = Order.succ τ}

open Iteration.ListName (prod)

theorem Saved.le {k : Label κ} (s : Saved B inf succ a k) (t : Saved B inf succ c k)
    (ht : a.height = c.height) (lt' : a.limit = c.limit)
    (eq : a.support = c.support) (l : a.first ≤ c.first) : a ≤ c := by
  have m := s.matches_at t ht lt' (by
    intro b _
    simp only [eq]) le_rfl l
  exact ⟨l,eq.ge,ht.ge,fun i v => m.2.1 i (v.trans ht.ge),
    fun b u i v => m.2.2 b ⟨eq.ge u,u⟩ i (v.trans ht.ge)⟩

theorem density (all : Complete B) (inf : ℵ₀ ≤ τ) (succ : κ = Order.succ τ)
    (le : κ ≤ ν) (high : μ ≤ ν) (pow : ν ^ τ = ν)
    (base : DenseSize ν P) : DenseSize ν (Sheet E D) := by
  obtain ⟨U,u,d⟩ := base
  have hi := (inf.trans ((Order.le_succ τ).trans_eq succ.symm)).trans le
  let A := {s : Set (Address κ μ) // #s ≤ τ}
  let F := {z : Sheet E D × Label κ // z.1.first ∈ U ∧ Saved B inf succ z.1 z.2}
  let key (z : F) : U × A × Index κ × Index κ × Label κ :=
    (⟨z.val.1.first,z.property.1⟩,⟨z.val.1.support,few succ z.val.1.small⟩,
      z.val.1.height,z.val.1.limit,z.val.2)
  have sz : #A ≤ ν := Preparation.bounded hi pow
    ((mk_subtype_le _).trans ((mk_ord_toType μ).le.trans high))
  have small : #(range key) ≤ ν :=
    (mk_set_le _).trans (prod hi u (prod hi sz (keys le hi)))
  choose g hg using fun x : range key => x.property
  let pick (x : range key) := (g x).val.1
  refine ⟨range pick,mk_range_le.trans small,fun a => ?_⟩
  obtain ⟨c,l,k,s⟩ := save all inf succ a
  obtain ⟨p,v,r⟩ := d c.first
  let z : F := ⟨(c.move p r,k),v,s.move r⟩
  let x : range key := ⟨key z,mem_range_self z⟩
  refine ⟨_,mem_range_self x,le_trans (b := z.val.1) ?_ ((c.move_le p r).trans l)⟩
  have eq : key (g x) = key z := hg x
  obtain ⟨u,e⟩ := Prod.mk.inj eq
  obtain ⟨v,e⟩ := Prod.mk.inj e
  obtain ⟨t,e⟩ := Prod.mk.inj e
  obtain ⟨w,n⟩ := Prod.mk.inj e
  exact (g x).property.2.le (n.symm ▸ z.property.2) t w (congrArg Subtype.val v)
    (congrArg Subtype.val u).le

end Sheet
end Continuum.Preparation.Batch.TableOrder
end
