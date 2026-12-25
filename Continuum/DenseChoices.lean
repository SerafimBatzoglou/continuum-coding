import Continuum.RaisedAddresses

/-! # Bounding witnesses to short families of dense requirements -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


theorem Bounded.dense (b : Bounded θ P) (sz : #I < θ) {F : I → J → P → Prop}
    (many : ∀ i q, q ≤ p → ∃ r ≤ q, ∃ j, F i j r)
    (down : ∀ i j q r, r ≤ q → F i j q → F i j r) :
    ∃ q ≤ p, ∃ S : Set J, #S < θ ∧ ∀ i r, r ≤ q → ∃ t ≤ r, ∃ j ∈ S, F i j t := by
  obtain ⟨G,g,w⟩ := select many down
  let D i j := cone p ⊓ G i j
  have one (i x y z) (m : (D i x).atCond z) (n : (D i y).atCond z) : x = y := by
    obtain ⟨r,d,e⟩ := m.1 z le_rfl
    exact g.single r e i x y (Value.down _ d m.2) (Value.down _ d n.2)
  obtain ⟨q,l,S,small,v⟩ := b sz D one p
  refine ⟨q,l,S,small,?_⟩
  intro i r k
  obtain ⟨t,d,j,m⟩ := (some_at ..).mp (g.total i) r (k.trans l)
  obtain ⟨z,e,f⟩ := w i j t m t le_rfl
  exact ⟨z,e.trans d,j,v t (d.trans k) i j
    ⟨fun _ u => ⟨_,le_rfl,u.trans (d.trans (k.trans l))⟩,m⟩,f⟩

theorem stage_bound (reg : θ.IsRegular) (sz : #I < θ) (x : I → Index θ) :
    ∃ t, ∀ i, x i < t := by
  have eq : Order.cof (Index θ) = θ := by
    unfold Index
    rw [Ordinal.cof_toType, reg.cof_ord]
  have nc : ¬ IsCofinal (range x) := fun co =>
    sz.not_ge (eq.ge.trans ((Order.cof_le co).trans mk_range_le))
  unfold IsCofinal at nc
  push Not at nc
  obtain ⟨i,hi⟩ := nc
  exact ⟨i,fun t => hi (x t) (mem_range_self _)⟩

theorem later_stage (reg : θ.IsRegular) (t : Index θ) : ∃ u, t < u := by
  obtain ⟨u,g⟩ := stage_bound reg (show #Unit < θ from mk_lt_aleph0.trans_le reg.aleph0_le)
    (fun _ => t)
  exact ⟨u,g ()⟩

end Continuum.Preparation.Batch.Grove
end
