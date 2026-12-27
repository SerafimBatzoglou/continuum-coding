import SingularSignalCount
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

theorem fromCode (e : p.code = q.code) (u : Compatible p.base q.base)
    (w : ∀ x ∈ p.s ∩ q.s, p.walk x = q.walk x) : Compatible p q := by
  obtain ⟨a,b⟩ := Prod.mk.inj e
  obtain ⟨c,d⟩ := Prod.mk.inj b
  apply compatible u (congrArg Subtype.val a) (congrArg Subtype.val c) _
    (fun i k => congrArg Subtype.val (w i k))
  have h := congrArg (fun s : Few Track => Subtype.val '' s.val) d
  change Subtype.val '' (p.walk '' p.s) = Subtype.val '' (q.walk '' q.s) at h
  rw [image_image,image_image] at h
  exact h

theorem knaster (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (kn : PairKnaster (Order.succ ℵ₁) P) :
    PairKnaster (Order.succ ℵ₁) (Board L) := by
  intro J g big
  obtain ⟨s,sz,c⟩ := kn (Board.base ∘ g) big
  have sz' := Order.succ_le_iff.mp sz
  obtain ⟨t,ts,ht,k⟩ := Delta.thin aleph0_lt_aleph_one.le s sz' (code ∘ g) (patterns ch)
  have n (i : t) : #((g i.val).s) < ℵ₁ :=
    (le_aleph0_iff_set_countable.mpr (g _).tiny).trans_lt aleph0_lt_aleph_one
  have fewI : Delta.FewRoots ℵ₁ I := by
    have h := Delta.successor_roots (V := I) (τ := ℵ₀) le_rfl (by
      rw [succ_aleph0]; exact capCH ch)
    rwa [succ_aleph0] at h
  obtain ⟨r,u,m,h⟩ := Delta.large_system isRegular_aleph_one fewI
    (fun i : t => (g i.val).s) ht n
  obtain ⟨i,hi⟩ := mk_ne_zero_iff.mp ((aleph_pos _).trans h).ne'
  have sr : #r ≤ ℵ₀ :=
    (mk_le_mk_of_subset (m.1 i hi)).trans (le_aleph0_iff_set_countable.mpr (g _).tiny)
  have b : #(r → Track) ≤ ℵ₁ := by
    rw [mk_arrow,Cardinal.lift_id,Cardinal.lift_id]
    exact ((power_le_power_right (tracks ch)).trans
      (power_le_power_left (aleph_pos _).ne' sr)).trans (capCH ch)
  obtain ⟨v,l,z,j⟩ := Delta.thin aleph0_lt_aleph_one.le u h
    (fun i : t => fun x : r => (g i.val).walk x.val) b
  refine ⟨Subtype.val '' v,Order.succ_le_iff.mpr
    (z.trans_eq (mk_image_eq Subtype.val_injective).symm),?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  apply fromCode (k _ x.property _ y.property) (c _ (ts x.property) _ (ts y.property))
  intro i hi
  by_cases a : x = y
  · rw [a]
  exact congrFun (j x hx y hy) ⟨i,m.2 _ (l hx) _ (l hy) a hi⟩

end Board
end Singular.Signal
end
