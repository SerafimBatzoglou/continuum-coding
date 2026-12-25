import Continuum.NumberedGrove

/-! # Combining root traces with the named tree products on exactly the shared indices -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
open BooleanTest.Game (left_at right_at pick_at)
variable {θ τ ρ : Cardinal.{0}} {P V I X Y : Type} [Preorder P]
  {p q r : P} {s : X → Set V} {idx : X → Index ρ} {W : X → P → Prop} {root : Set V}
variable {R : Type} [Preorder R] {π : Projection R P} {a : R}
open Grove (Node Levels SingleCC Agree branchAt moveTree agree_iff)
variable {B : Levels P θ ρ}

variable {J : Type}

def NodeOverlap (B : Levels P θ ρ) (M N : Node θ ρ → Value P) (p : P) :=
  ∀ q ≤ p, ∃ r ≤ q, ∃ v w, (M v).atCond r ∧ (N w).atCond r ∧
    Agree r (min v.1 w.1) (branchAt B v) (branchAt B w)

theorem Pools.shared (s₀ : Pools P θ τ ρ) (T : TraceRule θ π V) (f : X → R)
    (many : Abundant idx W p) (down : ∀ x q z, z ≤ q → W x q → W x z)
    (le : ∀ x q, W x q → q ≤ π.proj (f x))
    {L : J → Levels P θ ρ} (cc : Grove.ProductCC L)
    (S : X → Set J) (sz : ∀ x, #(S x) < θ) (N : X → J → Node θ ρ → Value P)
    (total : ∀ x q, W x q → ∀ b ∈ S x, (⨆ v, N x b v).atCond q) :
    ∃ z : R, ∃ x y, idx x < idx y ∧ π.proj z ≤ p ∧ W x (π.proj z) ∧ W y (π.proj z) ∧
      z ≤ f x ∧ z ≤ f y ∧
      ∀ b ∈ S x ∩ S y, NodeOverlap (L b) (N x b) (N y b) (π.proj z) := by
  let A (x) : Set (V ⊕ J) := Sum.inl '' (T.supp (f x)) ∪ Sum.inr '' (S x)
  have small (x) : #(A x) < θ :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt s₀.reg.aleph0_le
      (mk_image_le.trans_lt (T.small _)) (mk_image_le.trans_lt (sz x)))
  obtain ⟨q,l,D,m,r⟩ := s₀.root_search many small down
  let E : Set V := Sum.inl ⁻¹' D
  let U : Set J := Sum.inr ⁻¹' D
  have se : #E < θ := (mk_le_of_injective (f := fun b : E => (⟨Sum.inl b.val,b.property⟩ : D))
    (fun _ _ h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))).trans_lt m
  have su : #U < θ := (mk_le_of_injective (f := fun b : U => (⟨Sum.inr b.val,b.property⟩ : D))
    (fun _ _ h => Subtype.ext (Sum.inr.inj (congrArg Subtype.val h)))).trans_lt m
  obtain ⟨a,d,k,h⟩ := s₀.thin r down (fun x => T.trace E se (f x)) ((mk_ord_toType _).le.trans s₀.le)
  obtain ⟨v,e,x,y,g,⟨vx,fx⟩,⟨vy,fy⟩,_,_,sub,w⟩ := s₀.pair h small
    (fun _ _ _ l h => ⟨down _ _ _ l h.1,h.2⟩) cc U su (fun x b => N x b.val) (by
      intro x q u c b
      have o : Sum.inr b.val ∈ A x := c b.property
      exact total _ _ u.1 _ (by simpa [A] using o))
  have eq : T.supp (f x) ∩ T.supp (f y) ⊆ E :=
    fun b i => sub ⟨Or.inl (mem_image_of_mem _ i.1),Or.inl (mem_image_of_mem _ i.2)⟩
  obtain ⟨z,b,c,o⟩ := T.join E se _ _ eq (fx.trans fy.symm) v (le x _ vx) (le y _ vy)
  refine ⟨z,x,y,g,o.trans (e.trans (d.trans l)),down _ _ _ o vx,down _ _ _ o vy,b,c,?_⟩
  intro j n p k
  have u : j ∈ U := sub ⟨Or.inr (mem_image_of_mem _ n.1),Or.inr (mem_image_of_mem _ n.2)⟩
  exact w ⟨j,u⟩ p (k.trans o)

end Continuum.Preparation.Batch
end
