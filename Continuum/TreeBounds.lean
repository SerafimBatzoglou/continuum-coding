module

public import Continuum.CapTree

/-! # The cardinal arithmetic and the coordinate bound in §8 -/

@[expose] public section
noncomputable section
namespace Continuum.Sealing
open Cardinal Set

structure Arithmetic (θ ρ : Cardinal.{0}) : Prop where
  reg : θ.IsRegular
  eq : Order.succ θ = ρ
  pow : ∀ κ < θ, θ ^ κ ≤ θ
  exp : 2 ^ θ = ρ

variable {θ ρ : Cardinal.{0}}

theorem roots_of_pow (inf : ℵ₀ ≤ θ) (pow : ∀ κ < θ, θ ^ κ ≤ θ) (V : Type) :
    Delta.FewRoots θ V := by
  intro u hu
  let b (i : Index θ) := {s : Set V | s ⊆ u ∧ #s ≤ #(Iio i)}
  have small (i) : #(b i) ≤ θ := (mk_bounded_subset_le u _).trans
    ((power_le_power_right (max_le hu inf)).trans (pow _ (Index.small i)))
  have sub : {s : Set V | s ⊆ u ∧ #s < θ} ⊆ ⋃ i, b i := by
    intro s hs
    let i : Index θ := Index.ofOrd _ (ord_strictMono hs.2)
    refine mem_iUnion.mpr ⟨i,hs.1,?_⟩
    rw [← Index.rank_card,show Index.rank i = (#s).ord from Index.rank_ofOrd _,card_ord]
  exact (mk_le_mk_of_subset sub).trans (Delta.union_bound inf (mk_ord_toType _).le small)

namespace Arithmetic
variable (A : Arithmetic θ ρ)
include A

theorem high : RegularHeight ρ := by
  rw [← A.eq]
  exact ⟨isRegular_succ A.reg.aleph0_le,A.reg.aleph0_le.trans_lt (Order.lt_succ _)⟩

theorem lt : θ < ρ := (Order.lt_succ θ).trans_eq A.eq

theorem few (V : Type) : Delta.FewRoots θ V := roots_of_pow A.reg.aleph0_le A.pow V

theorem power : ρ ^ θ = ρ := by rw [← A.exp,← power_mul,mul_eq_self A.reg.aleph0_le]

theorem small {κ} (h : κ < ρ) : κ ≤ θ := Order.lt_succ_iff.mp (h.trans_eq A.eq.symm)

theorem count {V : Type} (size : #V ≤ ρ) :
    #(Index ρ × {z : Set V // #z ≤ θ}) ≤ ρ := by
  rw [mk_prod,lift_id,lift_id,show #(Index ρ) = ρ from mk_ord_toType _]
  have bound := (mk_bounded_set_le V θ).trans
    ((power_le_power_right (max_le size A.high.unct.le)).trans_eq A.power)
  exact (mul_le_mul' le_rfl bound).trans_eq (mul_eq_self A.high.unct.le)

theorem stems : #(Stem ρ) ≤ ρ := by
  let f : Stem ρ → Index ρ × {z : Set (Index ρ) // #z ≤ θ} := fun s =>
    (s.ht,⟨s.bits,(mk_le_mk_of_subset s.bd).trans (A.small (Index.small _))⟩)
  have inj : Function.Injective f :=
    fun _ _ e => Stem.ext (congrArg Prod.fst e) (congrArg (fun x => x.2.val) e)
  exact (mk_le_of_injective inj).trans (A.count (mk_ord_toType _).le)

theorem approximations : #(Approx θ ρ) ≤ ρ := by
  let f : Approx θ ρ → Index ρ × {z : Set (Stem ρ) // #z ≤ θ} := fun a =>
    (a.height,⟨a.body,a.body_size A.reg A.eq⟩)
  have recover (a : Approx θ ρ) : a.top = Stem.bits '' {s ∈ a.body | s.ht = a.height} := by
    ext x
    constructor
    · intro hx
      exact ⟨_,⟨Approx.project hx le_rfl,rfl⟩,inter_eq_self_of_subset_left (a.bounded x hx)⟩
    · rintro ⟨s,⟨⟨_,y,hy,fy⟩,he⟩,rfl⟩
      have eq : y ∩ Iio s.ht = s.bits := fy
      rw [he,inter_eq_self_of_subset_left (a.bounded y hy)] at eq
      exact eq ▸ hy
  have inj : Function.Injective f := by
    intro a b e
    have h : a.height = b.height := congrArg Prod.fst e
    have m : a.body = b.body := congrArg (fun x => x.2.val) e
    have t : a.top = b.top := by rw [recover a,recover b,m,h]
    cases a; cases b; congr
  exact (mk_le_of_injective inj).trans (A.count A.stems)

end Arithmetic
end Continuum.Sealing
end
