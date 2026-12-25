import Continuum.CollectedBlocks

/-! # Choosing simultaneous support bounds on antichains in the preceding forcing -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
variable {θ τ ρ : Cardinal.{0}} {P V I X Y : Type} [Preorder P]
  {p q r : P} {s : X → Set V} {idx : X → Index ρ} {W : X → P → Prop} {root : Set V}

namespace Pools

abbrev Row (p : P) := (Projection.id P).Row p (fun _ => True)

theorem row_select (F : P → X → Prop) (many : ∀ q ≤ p, ∃ r ≤ q, ∃ x, F r x) :
    ∃ D : Row p, ∃ f : D.dom → X, ∀ a, F a.val (f a) := by
  let U := {v | v ≤ p ∧ ∃ x, F v x}
  obtain ⟨T,sub,anti,pred⟩ := antichain U
  choose v g using fun t : T => (sub t.property).2
  have total (q : P) (l : q ≤ p) : ∃ r ∈ T, Compatible q r := by
    obtain ⟨r,k,m⟩ := many q l
    obtain ⟨z,e,w,u,b⟩ := pred r ⟨k.trans l,m⟩
    exact ⟨z,e,w,u.trans k,b⟩
  exact ⟨⟨T,anti,total,Subtype.val,fun _ => le_rfl,fun t => (sub t.property).1,
    fun _ => trivial⟩,v,g⟩

theorem capture_rows (a : Pools P θ τ ρ) (sz : #I ≤ τ) (H : I → Row p)
    (sets : ∀ i, (H i).dom → Set V) (small : ∀ i j, #(sets i j) ≤ τ)
    (ord : ∀ i, (H i).dom → Index ρ) (q : P) :
    ∃ r ≤ q, ∃ b, ∃ S : Set V, #S ≤ τ ∧
      ∀ i (j : (H i).dom), Compatible j.val r → ord i j < b ∧ sets i j ⊆ S :=
  a.capture sz (fun i => (H i).dom) (fun i _ m _ n co => by
    by_contra ne
    exact (H i).anti m n ne co) sets small ord q

structure Bounds (τ ρ : Cardinal.{0}) (V : Type) (p : P) where
  row : Row p
  data : row.dom → Index ρ × Set V
  small : ∀ j, #(data j).2 ≤ τ

def Stops (s : X → Set V) (idx : X → Index ρ) (W : X → P → Prop)
    (θ : Cardinal.{0}) (H : I → Bounds τ ρ V p) (z : Bounds τ ρ V p) :=
  ∀ k : z.row.dom, ∃ S : Set V,
    (∀ i (j : (H i).row.dom), Compatible j.val k.val → ((H i).data j).2 ⊆ S) ∧
    ∀ r : Delta.Roots θ S, Block s idx W r.val (z.data k).2 (z.data k).1 k.val

theorem next (a : Pools P θ τ ρ) (sz : #I ≤ τ) (H : I → Bounds τ ρ V p)
    (down : ∀ x q z, z ≤ q → W x q → W x z)
    (no : ∀ q ≤ p, ∀ r : Set V, #r < θ → ¬ Room τ s idx W r q) :
    ∃ z, Stops s idx W θ H z := by
  let F (q : P) (x : Index ρ × Set V) := #x.2 ≤ τ ∧ ∃ S : Set V,
    (∀ i (j : (H i).row.dom), Compatible j.val q → ((H i).data j).2 ⊆ S) ∧
    ∀ r : Delta.Roots θ S, Block s idx W r.val x.2 x.1 q
  obtain ⟨D,f,g⟩ := row_select (p := p) F (by
    intro q l
    obtain ⟨r,d,_,S,m,w⟩ := a.capture_rows sz (fun i => (H i).row)
      (fun i j => ((H i).data j).2) (fun i => (H i).small) (fun i j => ((H i).data j).1) q
    obtain ⟨z,k,b,U,c,e⟩ := a.blocks (p := r) (a.roots S m) (fun _ => W) Subtype.val
      (fun _ => down) (fun y t h => no t (h.trans (d.trans l)) y.val y.property.2)
    refine ⟨z,k.trans d,(b,U),c,S,?_,e⟩
    rintro i j ⟨v,y,n⟩
    exact (w i j ⟨v,y,n.trans k⟩).2)
  exact ⟨⟨D,f,fun j => (g j).1⟩,fun j => (g j).2⟩

end Pools
end Continuum.Preparation.Batch
end
