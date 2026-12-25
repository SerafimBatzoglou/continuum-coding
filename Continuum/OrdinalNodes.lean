import Continuum.NodeOrder

/-! # The three membership predicates on ordinal codes of the generic nodes -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}

variable {B : Levels P θ ρ} {R : Index ρ → P → Prop}

variable {τ : Cardinal.{0}}


variable {a b : Index θ} {u v w : Node θ ρ}

variable {C : Node θ ρ ↪ Index ρ} {r₁ r₂ r₃ : Index ρ}

def nodeCode (inf : ℵ₀ ≤ ρ) (le : θ ≤ ρ) : Node θ ρ ↪ Index ρ :=
  let A := Packing.coord inf
  (Function.Embedding.prodMap (Function.Embedding.refl _) (Packing.lift le)).trans
    (A.pair A).rank

abbrev Bits (ρ : Cardinal.{0}) (P : Type) [Preorder P] :=
  Fin 3 → Index ρ → Index ρ → Value P

def bits (C : Node θ ρ ↪ Index ρ) (B : Levels P θ ρ) : Bits ρ P
  | 0, x, y => (⨆ u, node B u ⊓ Value.const P (C u = x)) ⊓ Value.const P (Index.rank y = 0)
  | 1, x, y => ⨆ u, ⨆ v, edge B u v ⊓ Value.const P (C u = x ∧ C v = y)
  | 2, x, y => ⨆ u, node B u ⊓ Value.const P (C u = x ∧ u.1 = y)

theorem level_at : (bits C B 2 r₁ i).atCond p ↔
    ∃ u, (node B u).atCond p ∧ C u = r₁ ∧ u.1 = i := by
  constructor
  · intro m
    obtain ⟨q,_,u,_,e,f⟩ := (some_at ..).mp m p le_rfl
    refine ⟨u,Value.regular _ ?_,e,f⟩
    intro r l
    obtain ⟨s,d,v,g,t,_⟩ := (some_at ..).mp m r l
    obtain rfl := C.injective (t.trans e.symm)
    exact ⟨s,d,g⟩
  rintro ⟨u,m,e⟩
  exact pick_at u ⟨m,e⟩

theorem edge_bits : (bits C B 1 r₁ r₂).atCond p ↔
    ∃ u v, (edge B u v).atCond p ∧ C u = r₁ ∧ C v = r₂ := by
  constructor
  · intro m
    obtain ⟨q,_,u,n⟩ := (some_at ..).mp m p le_rfl
    obtain ⟨_,_,v,_,e,f⟩ := (some_at ..).mp n q le_rfl
    refine ⟨u,v,Value.regular _ ?_,e,f⟩
    intro r l
    obtain ⟨s,d,a,k⟩ := (some_at ..).mp m r l
    obtain ⟨z,t,b,g,x,y⟩ := (some_at ..).mp k s le_rfl
    obtain rfl := C.injective (x.trans e.symm)
    obtain rfl := C.injective (y.trans f.symm)
    exact ⟨z,t.trans d,g⟩
  rintro ⟨u,v,m,e⟩
  exact pick_at u (pick_at v ⟨m,e⟩)

theorem node_bits : (bits C B 0 r₁ r₂).atCond p ↔
    Index.rank r₂ = 0 ∧ (⨆ i, bits C B 2 r₁ i).atCond p := by
  rw [bits,inf_at]
  constructor
  · rintro ⟨m,v⟩
    refine ⟨v,(some_at ..).mpr ?_⟩
    intro q l
    obtain ⟨r,d,u,g,e⟩ := (some_at ..).mp m q l
    exact ⟨r,d,u.1,level_at.mpr ⟨u,g,e,rfl⟩⟩
  rintro ⟨v,m⟩
  refine ⟨(some_at ..).mpr ?_,v⟩
  intro q l
  obtain ⟨r,d,i,g⟩ := (some_at ..).mp m q l
  obtain ⟨u,k,e,_⟩ := level_at.mp g
  exact ⟨r,d,u,k,e⟩

end Continuum.Preparation.Batch.Grove
end
