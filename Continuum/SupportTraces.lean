import Continuum.NamedUnused

/-! # Relative joins determined by a small support and data on its root -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
variable {θ τ ρ : Cardinal.{0}} {P V I X Y : Type} [Preorder P]
  {p q r : P} {s : X → Set V} {idx : X → Index ρ} {W : X → P → Prop} {root : Set V}

variable {R : Type} [Preorder R] {π : Projection R P} {β : Cardinal.{0}}

structure Traces (π : Projection R P) (θ τ : Cardinal.{0}) (V : Type) where
  good : Set R
  dense : ∀ x, ∃ y ≤ x, y ∈ good
  supp : R → Set V
  small : ∀ x, #(supp x) < θ
  color : ∀ U : Set V, #U < θ → good → Index τ
  join : ∀ U sz (x y : good), supp x.val ∩ supp y.val ⊆ U →
    color U sz x = color U sz y → π.JoinOver x.val y.val

namespace Traces

theorem make {K : Type} (inf : ℵ₀ ≤ β) (succ : θ = Order.succ β) (le : θ ≤ τ)
    (pow : τ ^ β ≤ τ) (sz : #K ≤ τ) (supp : R → Set V) (small : ∀ x, #(supp x) < θ)
    (slot : R → V → Index β) (D : R → K → Prop)
    (dense : ∀ x, ∃ y ≤ x, ∃ k, D y k)
    (join : ∀ x y k, D x k → D y k → (∀ b ∈ supp x ∩ supp y, slot x b = slot y b) →
      π.JoinOver x y) : Nonempty (Traces π θ τ V) := by
  let G := {y | ∃ k, D y k}
  choose f g using fun y : G => y.property
  have hi := inf.trans ((Order.le_succ _).trans (succ.ge.trans le))
  have key (U : Set V) (h : #U < θ) : #(K × (U → Index β)) ≤ τ := by
    apply Iteration.ListName.prod hi sz
    rw [mk_arrow,lift_id,lift_id,show #(Index β) = β from mk_ord_toType _]
    apply le_trans _ pow
    exact (power_le_power_right ((Order.le_succ _).trans (succ.ge.trans le))).trans
      (power_le_power_left (aleph0_pos.trans_le hi).ne' (Order.lt_succ_iff.mp (h.trans_eq succ)))
  let e (U) (h) := ((le_def _ _).mp ((key U h).trans_eq (mk_ord_toType _).symm)).some
  refine ⟨⟨G,dense,supp,small,fun U h y => e U h (f y,fun v => slot y.val v.val),?_⟩⟩
  intro U h x y sub eq
  obtain ⟨k,o⟩ := Prod.mk.inj ((e U h).injective eq)
  exact join _ _ _ (g x) (k.symm ▸ g y) (fun b m => congrFun o ⟨b,sub m⟩)

open Grove (Node Levels ProductCC Overlap)

theorem pair (t : Traces π θ τ V) (s : Pools P θ τ ρ)
    (f : X → t.good) (many : Abundant idx W p) (down : ∀ x q z, z ≤ q → W x q → W x z)
    (below : ∀ x q, W x q → q ≤ π.proj (f x).val)
    {L : I → Levels P θ ρ} (cc : ProductCC L) (u : Set I) (sz : #u < θ)
    (N : X → u → Node θ ρ → Value P) (total : ∀ x q, W x q → ∀ b, (⨆ v, N x b v).atCond q) :
    ∃ z : R, ∃ x y, idx x < idx y ∧ π.proj z ≤ p ∧ W x (π.proj z) ∧
      W y (π.proj z) ∧ z ≤ (f x).val ∧ z ≤ (f y).val ∧ Overlap L (N x) (N y) (π.proj z) := by
  let S (x : X) := t.supp (f x).val
  have small (x) : #(S x) < θ := t.small _
  obtain ⟨q,l,B,m,r⟩ := s.root_search many small down
  obtain ⟨a,d,k,h⟩ := s.thin r down (fun x => t.color B m (f x)) (mk_ord_toType _).le
  obtain ⟨v,e,x,y,g,⟨vx,fx⟩,⟨vy,fy⟩,_,_,sub,w⟩ := s.pair h small
    (fun _ _ _ l h => ⟨down _ _ _ l h.1,h.2⟩) cc u sz N (fun _ _ h _ => total _ _ h.1)
  obtain ⟨z,b,c,o⟩ := t.join B m _ _ sub (fx.trans fy.symm) v (below _ _ vx) (below _ _ vy)
  exact ⟨z,x,y,g,o.trans (e.trans (d.trans l)),down _ _ _ o vx,down _ _ _ o vy,
    b,c,fun i q k => w i q (k.trans o)⟩

end Traces

end Continuum.Preparation.Batch
end
