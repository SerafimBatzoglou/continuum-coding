import Continuum.GenericLevels

/-! # Canonical labels for paths in named levels and the predecessor relation -/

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


abbrev Node (θ ρ : Cardinal.{0}) := Index ρ × Index θ

def samePath (i : Index ρ) (x y : Path P ρ) :=
  Value.close fun p => Agree p i x y

theorem samePath_at : (samePath i x y).atCond p ↔ Agree p i x y :=
  ⟨Agree.dense,fun m q l => ⟨q,le_rfl,m.down l⟩⟩

def branchAt (B : Levels P θ ρ) (s : Node θ ρ) := B s.1 s.2

def node (B : Levels P θ ρ) (s : Node θ ρ) :=
  (⨆ d : Iio s.2, samePath s.1 (branchAt B s) (B s.1 d.val))ᶜ

def edge (B : Levels P θ ρ) (s t : Node θ ρ) :=
  node B s ⊓ node B t ⊓ Value.const P (s.1 < t.1) ⊓ samePath s.1 (branchAt B s) (branchAt B t)

variable {a b : Index θ} {v w z' : Node θ ρ}

theorem taken (m : (node B (i,a)).atCond p) (d : b < a)
    (w : Agree p i (B i a) (B i b)) : False :=
  m p le_rfl (pick_at (⟨b,d⟩ : Iio a) (samePath_at.mpr w))

theorem unique_label (m : (node B (i,a)).atCond p) (n : (node B (i,b)).atCond p)
    (w : Agree p i (B i a) (B i b)) : a = b := by
  rcases lt_trichotomy a b with l|l|l
  · exact False.elim (taken n l w.symm)
  · exact l
  exact False.elim (taken m l w)

theorem Through.label (g : Through p i (B i) x) :
    ∃ q ≤ p, ∃ a, (node B (i,a)).atCond q ∧ Agree q i x (B i a) := by
  let S := {a | ∃ q ≤ p, Agree q i x (B i a)}
  obtain ⟨q,l,a,w⟩ := g p le_rfl
  obtain ⟨b,⟨r,d,y⟩,least⟩ := wellFounded_lt.has_min S ⟨a,q,l,w⟩
  refine ⟨r,d,b,?_,y⟩
  intro z v m
  obtain ⟨t,e,c,n⟩ := (some_at ..).mp m z le_rfl
  exact least c.val ⟨t,e.trans (v.trans d),(y.down (e.trans v)).trans (samePath_at.mp n)⟩
    c.property

theorem edge_at : (edge B v w).atCond p ↔ (node B v).atCond p ∧ (node B w).atCond p ∧
    v.1 < w.1 ∧ Agree p v.1 (branchAt B v) (branchAt B w) := by
  rw [edge,inf_at,inf_at,inf_at,samePath_at]
  exact ⟨fun ⟨⟨⟨m,n⟩,t⟩,u⟩ => ⟨m,n,t,u⟩,fun ⟨m,n,t,u⟩ => ⟨⟨⟨m,n⟩,t⟩,u⟩⟩

theorem edge_trans (m : (edge B v w).atCond p) (n : (edge B w z').atCond p) :
    (edge B v z').atCond p := by
  obtain ⟨g,_,l,y⟩ := edge_at.mp m
  obtain ⟨_,t,d,z⟩ := edge_at.mp n
  exact edge_at.mpr ⟨g,t,l.trans d,y.trans (z.cut l.le)⟩

end Continuum.Preparation.Batch.Grove
end
