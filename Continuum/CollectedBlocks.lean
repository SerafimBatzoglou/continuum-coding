import Continuum.CollectedPools

/-! # Blocking all small roots at once by local collection -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
variable {θ τ ρ : Cardinal.{0}} {P V I X Y : Type} [Preorder P]
  {p q r : P} {s : X → Set V} {idx : X → Index ρ} {W : X → P → Prop} {root : Set V}

namespace Pools

theorem blocks (a : Pools P θ τ ρ) (size : #Y ≤ τ) (T : Y → X → P → Prop)
    (r : Y → Set V) (down : ∀ y x q z, z ≤ q → T y x q → T y x z)
    (no : ∀ y, ∀ q ≤ p, ¬ Room τ s idx (T y) (r y) q) :
    ∃ q ≤ p, ∃ b, ∃ U : Set V, #U ≤ τ ∧ ∀ y, Block s idx (T y) (r y) U b q := by
  let D y := {q | ∃ b, ∃ U : Set V, #U ≤ τ ∧ Block s idx (T y) (r y) U b q}
  have many (y q) (l : q ≤ p) : ∃ t ≤ q, t ∈ D y := by
    have h := no y q l
    unfold Room at h
    push Not at h
    exact h
  obtain ⟨q,l,S,sub,sz,hit⟩ := a.collect.select a.inf size D p
  let J := Σ y, ↥(S y)
  choose b U z g using fun j : J => sub j.1 j.2.property
  obtain ⟨h,tall⟩ := a.high.strict_bound (sz.trans_lt a.gap) b
  refine ⟨q,l,h,_,Delta.union_bound a.inf sz z,?_⟩
  intro y t d x w k m e
  obtain ⟨v,u,c⟩ := many y t (d.trans l)
  obtain ⟨r,n,o,f,j⟩ := hit y v (u.trans d) c
  let i : J := ⟨y,r,n⟩
  exact g i o j x (down y x t o (f.trans u) w) ((tall i).le.trans k) m
    ((inter_subset_inter_right _ (subset_iUnion U i)).trans e)

theorem thin (a : Pools P θ τ ρ) (h : Room τ s idx W root p)
    (down : ∀ x q z, z ≤ q → W x q → W x z) (f : X → Y) (size : #Y ≤ τ) :
    ∃ q ≤ p, ∃ y, Room τ s idx (fun x t => W x t ∧ f x = y) root q := by
  by_contra! bad
  obtain ⟨q,l,b,U,z,g⟩ := a.blocks size (fun y x t => W x t ∧ f x = y) (fun _ => root)
    (fun _ x q t k m => ⟨down x q t k m.1,m.2⟩) (fun y q l => bad q l y)
  obtain ⟨t,d,x,w,m,u,e⟩ := h q l b U z
  exact g (f x) t d x ⟨w,rfl⟩ m u e

end Pools
end Continuum.Preparation.Batch
end
