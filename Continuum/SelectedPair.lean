import Continuum.SelectedClosure

/-! # Compatibility in a named selection together with spare factors -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing
variable {β θ ρ κ μ : Cardinal.{0}} {P R I : Type} [Preorder P] [Preorder R]
    {A : Arithmetic θ ρ} {Z : I → Stem ρ → Value P}
    {π : Projection R P} {C : I → Value R}

namespace PickOrder
variable {V X : Type} {p : P} {idx : X → Index ρ} {W : X → P → Prop}

theorem merge (inf : ℵ₀ ≤ θ) {x y : PickOrder θ π Z C}
    {r : R} (l : r ≤ x.first) (k : r ≤ y.first)
    (both : ∀ i (h : i ∈ x.supp) (g : i ∈ y.supp), ∃ b,
      (Z i b).atCond (π.proj r) ∧ b ≤ x.node ⟨i,h⟩ ∧ b ≤ y.node ⟨i,g⟩) :
    ∃ z ≤ x, z ≤ y ∧ z.first = r := by
  let u := x.supp ∪ y.supp
  have fit (i : u) : ∃ b, (Z i.val b).atCond (π.proj r) ∧
      (∀ h, b ≤ x.node ⟨i.val,h⟩) ∧ (∀ h, b ≤ y.node ⟨i.val,h⟩) := by
    by_cases h : i.val ∈ x.supp
    · by_cases g : i.val ∈ y.supp
      · obtain ⟨b,m,a,d⟩ := both _ h g
        exact ⟨b,m,fun _ => a,fun _ => d⟩
      exact ⟨_,Value.down _ (π.mono l) (x.valid ⟨_,h⟩),fun _ => le_rfl,
        fun m => (g m).elim⟩
    have g := i.property.resolve_left h
    exact ⟨_,Value.down _ (π.mono k) (y.valid ⟨_,g⟩),fun m => (h m).elim,fun _ => le_rfl⟩
  choose b m a d using fit
  have act (i : u) : (C i.val).atCond r := by
    rcases i.property with h|g
    · exact Value.down _ l (x.active ⟨_,h⟩)
    · exact Value.down _ k (y.active ⟨_,g⟩)
  have small := (mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt inf x.small y.small)
  exact ⟨⟨r,u,small,b,act,m⟩,⟨l,fun i h => ⟨Or.inl h,a ⟨i,Or.inl h⟩ h⟩⟩,
    ⟨k,fun i h => ⟨Or.inr h,d ⟨i,Or.inr h⟩ h⟩⟩,rfl⟩

theorem pair (t : TreesAt A Z) (cl : ShortClosed ρ P) (T : TraceRule θ π V)
    (x : X → PickOrder θ π Z C) (many : Abundant idx W p)
    (down : ∀ a q r, r ≤ q → W a q → W a r)
    (below : ∀ a q, W a q → q ≤ π.proj (x a).first)
    (u : Set I) (size : #u < θ) (F : X → u → Stem ρ)
    (spare : ∀ a q, W a q → ∀ i : u,
      i.val ∉ (x a).supp ∧ (Z i.val (F a i)).atCond q) :
    ∃ z : PickOrder θ π Z C, ∃ a b, idx a ≠ idx b ∧ π.proj z.first ≤ p ∧
      W a (π.proj z.first) ∧ W b (π.proj z.first) ∧ z ≤ x a ∧ z ≤ x b ∧
      ∀ i : u, ∃ w, (Z i.val w).atCond (π.proj z.first) ∧ w ≤ F a i ∧ w ≤ F b i := by
  classical
  let s (a : X) := combinedSupport (T.supp (x a).first) (x a).supp
  have sz (a) : #(s a) < θ := support_small A.reg.aleph0_le (T.small _) (x a).small
  obtain ⟨q,l,r,c,h⟩ := root_search A cl many sz
  let f (a : X) := T.trace _ (left_small c) (x a).first
  obtain ⟨v,k,e,g⟩ := h.thin A cl f (mk_ord_toType _).le
  let U := (Sum.inr ⁻¹' r : Set I) ∪ u
  have sc : #U < θ := (mk_union_le _ _).trans_lt
    (Cardinal.add_lt_of_lt A.reg.aleph0_le (right_small c) size)
  obtain ⟨o⟩ := Index.nonempty A.high.unct.le
  let G (a : X) (i : U) := if m : i.val ∈ (x a).supp then (x a).node ⟨_,m⟩
    else if n : i.val ∈ u then F a ⟨_,n⟩ else Stem.cut ∅ o
  have ok (a w) (m : W a w ∧ f a = e) (d : r ⊆ s a) (i : U) :
      (Z i.val (G a i)).atCond w := by
    unfold G
    split
    · next h => exact Value.down _ (below _ _ m.1) ((x a).valid ⟨_,h⟩)
    · next h =>
      have n : i.val ∈ u := by
        rcases i.property with n|n
        · have mem : Sum.inr i.val ∈ s a := d n
          simp [s,combinedSupport,h] at mem
        · exact n
      rw [dite_eq_left n]
      exact (spare a w m.1 ⟨_,n⟩).2
  obtain ⟨p',d,a,b,ne,⟨ha,ea⟩,⟨hb,eb⟩,_,_,sub,w,wa,wb,m⟩ := g.pair t cl sz
    (fun _ _ _ l h => ⟨down _ _ _ l h.1,h.2⟩) U sc G ok
  obtain ⟨z,za,zb,zp⟩ := T.join _ (left_small c) _ _ (fun i h =>
    sub ⟨Or.inl (mem_image_of_mem _ h.1),Or.inl (mem_image_of_mem _ h.2)⟩)
    (ea.trans eb.symm) p' (below _ _ ha) (below _ _ hb)
  have valid (i : U) := Value.down _ zp (m i)
  obtain ⟨y,ya,yb,eq⟩ := merge (x := x a) (y := x b) A.reg.aleph0_le za zb (by
    intro i ua ub
    let j : U := ⟨i,Or.inl (sub ⟨Or.inr (mem_image_of_mem _ ua),Or.inr (mem_image_of_mem _ ub)⟩)⟩
    exact ⟨_,valid j,by simpa [G,j,ua] using wa j,by simpa [G,j,ub] using wb j⟩)
  refine ⟨y,a,b,ne,?_⟩
  rw [eq]
  refine ⟨zp.trans (d.trans (k.trans l)),down _ _ _ zp ha,down _ _ _ zp hb,ya,yb,?_⟩
  intro i
  let j : U := ⟨i.val,Or.inr i.property⟩
  exact ⟨_,valid j,by simpa [G,j,(spare _ _ ha i).1,i.property] using wa j,
    by simpa [G,j,(spare _ _ hb i).1,i.property] using wb j⟩

end PickOrder

end Continuum.Preparation
end
