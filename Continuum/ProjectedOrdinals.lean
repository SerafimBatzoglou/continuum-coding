import Continuum.PositionComparison

/-! # Transporting an ordinal-valued name through a projection -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {i j n : ℕ}

open Iteration.Final (Same reads reads_iff)
open BooleanTest (lit)
variable {J : Type} {p q : P}

open BooleanTest StationaryName
variable {R : Type} [Preorder R] {π : Projection R P} {r : R}

open Set
variable {a : I} {b : J}


open FiniteHeight.Values (Jech615 RealizesRelation FoundedAt ExtensionalAt downSequence)
variable {E : Index κ → I → Value P} {u v w : Index κ}

variable [Nonempty P] {g : Iio u → Obj P} {α β : Ordinal.{0}}

variable [Nonempty R] {x y : Obj P} {z t : Obj R}


def Carries (π : Projection R P) (α : Ordinal.{0}) (x : Obj P) (z : Obj R) :=
  ∀ δ < α, ∀ s, (x =ᴮ ground P δ).atCond (π.proj s) → (z =ᴮ ground R δ).atCond s

theorem carry (π : Projection R P) (α : Ordinal.{0}) (x : Obj P) :
    ∃ z, Carries π α x z := by
  let A (δ : α.ToType) := pull π (x =ᴮ ground P δ.toOrd.val)
  obtain ⟨z,h⟩ := mixing_lemma A (fun i : α.ToType => ground R i.toOrd.val) (by
    intro i j r m
    have e : i.toOrd.val = j.toOrd.val := point_value (eq_trans
      (eq_flip (show (x =ᴮ ground P i.toOrd.val).atCond (π.proj r) from m.1)) m.2)
    rw [e]
    exact eq_refl _ _)
  refine ⟨z,?_⟩
  intro δ d s e
  have u := h (Ordinal.ToType.mk ⟨δ,d⟩)
  have e' : (Ordinal.ToType.mk (⟨δ,d⟩ : Iio α)).toOrd = ⟨δ,d⟩ :=
    Ordinal.ToType.mk.symm_apply_apply _
  simp only [A,e'] at u
  exact u s e

theorem Carries.decide (h : Carries π α x z)
    (m : (x ∈ᴮ ground P α).atCond (π.proj r)) :
    ∃ s ≤ r, ∃ δ < α, (x =ᴮ ground P δ).atCond (π.proj s) ∧ (z =ᴮ ground R δ).atCond s := by
  obtain ⟨q,l,δ,d,e⟩ := (mem_ground ..).mp m _ le_rfl
  obtain ⟨s,k,a⟩ := π.lift r q l
  exact ⟨s,k,δ,d,Value.down _ a e,h δ d s (Value.down _ a e)⟩

theorem Carries.mem (h : Carries π α x z) (m : (x ∈ᴮ ground P α).atCond (π.proj r)) :
    (z ∈ᴮ ground R α).atCond r := by
  apply (mem_ground ..).mpr
  intro s l
  obtain ⟨v,k,δ,d,_,e⟩ := h.decide (Value.down _ (π.mono l) m)
  exact ⟨v,k,δ,d,e⟩

theorem Carries.link (a : Carries π α x z) (b : Carries π α y t)
    (m : (x ∈ᴮ ground P α).atCond (π.proj r)) (n : (y ∈ᴮ ground P α).atCond (π.proj r)) :
    (x ∈ᴮ y).atCond (π.proj r) ↔ (z ∈ᴮ t).atCond r := by
  constructor
  · intro g
    apply Value.regular
    intro s l
    obtain ⟨v,k,δ,_,e,f⟩ := a.decide (Value.down _ (π.mono l) m)
    obtain ⟨w,d,γ,_,h,j⟩ := b.decide (Value.down _ (π.mono (k.trans l)) n)
    have lt := lt_of_mem (mem_subst (Value.down _ (π.mono d) e) h
      (Value.down _ (π.mono (d.trans (k.trans l))) g))
    exact ⟨w,d.trans k,mem_subst (eq_flip (Value.down _ d f)) (eq_flip j) (mem_lt lt w)⟩
  · intro g
    apply Value.regular
    intro q l
    obtain ⟨s,d,k⟩ := π.lift r q l
    obtain ⟨v,u,δ,_,e,f⟩ := a.decide (Value.down _ (π.mono d) m)
    obtain ⟨w,i,γ,_,h,j⟩ := b.decide (Value.down _ (π.mono (u.trans d)) n)
    have lt := lt_of_mem (mem_subst (Value.down _ i f) j (Value.down _ (i.trans (u.trans d)) g))
    exact ⟨π.proj w,(π.mono (i.trans u)).trans k,
      mem_subst (eq_flip (Value.down _ (π.mono i) e)) (eq_flip h) (mem_lt lt _)⟩



theorem Carries.reflect (a : Carries π α x z) (b : Carries π α y t)
    (m : (x ∈ᴮ ground P α).atCond (π.proj r)) (n : (y ∈ᴮ ground P α).atCond (π.proj r))
    (e : (z =ᴮ t).atCond r) : ∃ s ≤ r, (x =ᴮ y).atCond (π.proj s) := by
  obtain ⟨v,k,δ,_,f,h⟩ := a.decide m
  obtain ⟨w,l,γ,_,d,g⟩ := b.decide (Value.down _ (π.mono k) n)
  have eq := point_value (eq_trans (eq_flip (Value.down _ l h))
    (eq_trans (Value.down _ (l.trans k) e) g))
  subst γ
  exact ⟨w,l.trans k,eq_trans (Value.down _ (π.mono l) f) (eq_flip d)⟩

theorem carry_range {g : I → Obj P} {h : I → Obj R}
    (a : ∀ i, Carries π α (g i) (h i)) (m : (family g =ᴮ ground P α).atCond (π.proj r)) :
    (family h =ᴮ ground R α).atCond r := by
  apply (SmallName.Internal.eq_iff ..).mpr
  intro x s l
  constructor
  · intro b
    apply Value.regular
    intro t k
    obtain ⟨v,d,i,e⟩ := (family_mem ..).mp b t k
    have z := mem_subst (eq_refl _ _) (Value.down _ (π.mono (d.trans (k.trans l))) m)
      (family_entry g i (π.proj v))
    exact ⟨v,d,mem_subst (eq_flip e) (eq_refl _ _) ((a i).mem z)⟩
  · intro b
    apply (family_mem ..).mpr
    intro t k
    obtain ⟨v,d,δ,lt,e⟩ := (mem_ground ..).mp b t k
    have z := mem_subst (eq_refl _ _) (eq_flip (Value.down _ (π.mono (d.trans (k.trans l))) m))
      (mem_lt lt (π.proj v))
    obtain ⟨p,c,i,f⟩ := (family_mem ..).mp z _ le_rfl
    obtain ⟨w,j,n⟩ := π.lift _ _ c
    exact ⟨w,j.trans d,i,eq_trans (Value.down _ j e)
      (eq_flip (a i δ lt w (eq_flip (Value.down _ n f))))⟩

end Continuum.Preparation.Batch
end
