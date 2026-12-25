import Continuum.ChosenLength

/-! # Deciding two arbitrary ordinal names of the first extension -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName BooleanTest Preparation

variable {P R T : Type} [Preorder P] [Preorder R] [Preorder T]
    {π : Projection R P} {a : Value P}

open scoped Flypitch bSet
open SmallName.Internal bSet
variable [Nonempty P]

theorem bounded_name (x : Obj P) :
    ∃ ν : Cardinal.{0}, ∀ κ ≥ ν, Packed κ x := by
  induction x with
  | mk I f w ih =>
    choose ν h using ih
    refine ⟨max ℵ₀ (max #I (Cardinal.sum ν)),?_⟩
    intro κ l
    obtain ⟨inf,m⟩ := max_le_iff.mp l
    obtain ⟨size,b⟩ := max_le_iff.mp m
    exact Packed.of_members inf size (fun i => h i κ ((Cardinal.le_sum ν i).trans b))

theorem decide_ordinal (x : Obj P) (p : P) (ord : OrdAt x p) :
    ∃ q ≤ p, ∃ b : Ordinal.{0}, (x =ᴮ ground P b).atCond q := by
  obtain ⟨ν,h⟩ := bounded_name x
  let κ := max ν (max ℵ₀ #P)
  have inf : ℵ₀ ≤ κ := (le_max_left _ _).trans (le_max_right _ _)
  have cap : AntichainBound κ P := fun t _ =>
    (mk_set_le _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have m := (h κ (le_max_left _ _)).in_domain inf cap.collects le_rfl p
  obtain ⟨q,l,b,_,d⟩ := (mem_ground ..).mp (small_ord inf cap.collects _ ord m) p le_rfl
  exact ⟨q,l,b,d⟩

theorem decide_parameters (x y : Obj P) (hx : ordinalValue x = ⊤) (hy : ordinalValue y = ⊤) :
    ∃ (J : Type) (C : ChoiceName P J) (u v : J → Ordinal.{0}),
      ∀ i, C.value i ≤ (x =ᴮ ground P (u i)) ⊓ (y =ᴮ ground P (v i)) := by
  let S := {p : P | ∃ u v : Ordinal.{0}, (x =ᴮ ground P u).atCond p ∧ (y =ᴮ ground P v).atCond p}
  have dense (p : P) : ∃ q ≤ p, q ∈ S := by
    obtain ⟨s,l,u,g⟩ := decide_ordinal x p ((ordinal_iff ..).mp (by rw [hx]; trivial))
    obtain ⟨t,k,v,h⟩ := decide_ordinal y s ((ordinal_iff ..).mp (by rw [hy]; trivial))
    exact ⟨t,k.trans l,u,v,Value.down _ k g,h⟩
  obtain ⟨A,sub,anti,pred⟩ := antichain S
  have total : (⨆ i : A, cone i.val) = ⊤ := by
    apply top_unique
    intro p _
    apply (some_at ..).mpr
    intro q _
    obtain ⟨r,l,h⟩ := dense q
    obtain ⟨t,ht,z,k,m⟩ := pred _ h
    exact ⟨z,k.trans l,⟨t,ht⟩,fun _ d => ⟨_,le_rfl,d.trans m⟩⟩
  have unique (p : P) (i j : A) (h : (cone i.val).atCond p) (g : (cone j.val).atCond p) :
      i = j := by
    obtain ⟨r,l,m⟩ := h p le_rfl
    obtain ⟨s,k,n⟩ := g r l
    exact Subtype.ext (by_contra fun ne => anti i.property j.property ne ⟨s,k.trans m,n⟩)
  choose u v e d using fun i : A => sub i.property
  exact ⟨A,⟨fun i => cone i.val,total,unique⟩,u,v,fun i => le_cone.mpr ⟨e i,d i⟩⟩

end Continuum.Iteration.Prescribe
end
