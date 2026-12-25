import Continuum.SelectedPair

/-! # The quotient chain condition and preservation of each unselected factor -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing
variable {β θ ρ κ μ : Cardinal.{0}} {P R I : Type} [Preorder P] [Preorder R]
    {A : Arithmetic θ ρ} {Z : I → Stem ρ → Value P}
    {π : Projection R P} {C : I → Value R}

/-- Pairs of nodes from distinct rows of any proposed antichain on a cone.
A common extension of stems in a tree is the longer of the two stems. -/
def StemCC (N : Stem ρ → Value P) (p : P) :=
  ∀ D : Index ρ → Stem ρ → P → Prop,
    (∀ j q, q ≤ p → ∃ r ≤ q, ∃ s, D j s r) →
    (∀ j s r, D j s r → (N s).atCond r) →
    ∃ j k, j ≠ k ∧ ∃ x y s t, D j s x ∧ D k t y ∧ Compatible x y ∧ Compatible s t

namespace PickOrder
variable {V : Type}

theorem quotient (t : TreesAt A Z) (cl : ShortClosed ρ P) (T : TraceRule θ π V) :
    (prior (θ := θ) (π := π) (Z := Z) (C := C)).QuotientCC ρ := by
  intro p X act conflict
  by_contra! bad
  let W (a : Index ρ × PickOrder θ π Z C) (q : P) :=
    q ≤ π.proj a.2.first ∧ (X a.1 a.2).atCond q
  have many : Abundant Prod.fst W p := by
    intro q l b
    obtain ⟨r,k,i,x,g,m⟩ := bad q l b
    obtain ⟨s,d,u⟩ := act r (k.trans l) i x g _ le_rfl
    exact ⟨s,d.trans k,(i,x),⟨u,Value.down _ d g⟩,m⟩
  obtain ⟨z,a,b,ne,l,ha,hb,za,zb,_⟩ := pair t cl T Prod.snd many
    (fun _ _ _ l m => ⟨l.trans m.1,Value.down _ l m.2⟩) (fun _ _ h => h.1)
    ∅ (by simpa using (aleph0_pos.trans_le A.reg.aleph0_le))
    (fun _ i => False.elim i.property) (fun _ _ _ i => False.elim i.property)
  exact conflict _ l _ _ ne _ _ ha.2 hb.2 z za zb (le_cone.mp le_rfl)

theorem unused (t : TreesAt A Z) (cl : ShortClosed ρ P) (T : TraceRule θ π V)
    (p : PickOrder θ π Z C) (i : I) (no : (C i)ᶜ.atCond p.first) :
    StemCC (fun s => pull prior (Z i s)) p := by
  intro D dense valid
  let B := Index ρ × PickOrder θ π Z C × Stem ρ
  let W (a : B) (q : P) := q ≤ π.proj a.2.1.first ∧ a.2.1 ≤ p ∧ D a.1 a.2.2 a.2.1
  have many : Abundant Prod.fst W (π.proj p.first) := by
    intro q l b
    obtain ⟨r,k,d⟩ := prior.lift p q l
    obtain ⟨v,e,s,h⟩ := dense b r k
    exact ⟨π.proj v.first,(π.mono e.1).trans d,(b,v,s),⟨le_rfl,e.trans k,h⟩,le_rfl⟩
  have small : #({i} : Set I) < θ := by
    rw [mk_singleton]
    exact one_lt_aleph0.trans_le A.reg.aleph0_le
  obtain ⟨z,a,b,ne,_,ha,hb,za,zb,m⟩ := pair t cl T (fun a => a.2.1) many
    (fun _ _ _ l h => ⟨l.trans h.1,h.2⟩) (fun _ _ h => h.1)
    {i} small (fun a _ => a.2.2) (by
      rintro a q h ⟨j,hj⟩
      obtain rfl : j = i := hj
      exact ⟨fun u => no _ h.2.1.1 (a.2.1.active ⟨_,u⟩),
        Value.down _ h.1 (valid _ _ _ h.2.2)⟩)
  obtain ⟨w,_,e,f⟩ := m ⟨i,rfl⟩
  exact ⟨_,_,ne,_,_,_,_,ha.2.2,hb.2.2,⟨z,za,zb⟩,w,e,f⟩

end PickOrder

end Continuum.Preparation
end
