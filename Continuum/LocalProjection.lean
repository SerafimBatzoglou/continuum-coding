import Continuum.CombinedLevel

/-! # Exact projection to the three numbered supports once their labels are fixed -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

open BooleanTest Test
variable {B : Set Mu} {z w : V → Mu → Mu}

open Preparation Exclusion
variable {X Y : Type} [Preorder R] {π : Projection R P}
variable {L : LabelsAt P V}

namespace Whole
variable {D C F : Type} {l : Set D → RealCode} {e : D ↪ V}
    {a : C ↪ X} {b : F ↪ Y}

abbrev Slice (L : LabelsAt P V) (p : P) (X Y : Type) :=
  {r : Whole L X Y // r.1.1.first ≤ p}

def Frozen (L : LabelsAt P V) (p : P) (l : Set D → RealCode) (e : D ↪ V) :=
  ∀ q ≤ p, Q.Preserves l (known L q) e

def castLevel {K : Set V → RealCode} (H : Set V → RealCode) (u : Level K X Y) :
    Level H X Y := ((retype H u.1.1,u.1.2),u.2)

def restrictTo (l : Set D → RealCode) (e : D ↪ V) (a : C ↪ X) (b : F ↪ Y)
    (u : Slice L p X Y) := Level.pull l e a b (flat u.val)

theorem exact (ok : Frozen L p l e) (a : C ↪ X) (b : F ↪ Y)
    (u : Slice L p X Y) (v : Level l C F) (h : v ≤ restrictTo l e a b u) :
    ∃ w ≤ u, restrictTo l e a b w = v := by
  let q := u.val.1.1.first
  let x := castLevel (known L q) (flat u.val)
  obtain ⟨y,k,r⟩ := Level.exact_lift (ok q u.property) a b x v h
  let w := atBase L q (castLevel (fun _ => ∅) y)
  exact ⟨⟨w,u.property⟩,⟨⟨⟨le_rfl,k.1.1⟩,k.1.2⟩,k.2⟩,r⟩

def project (ok : Frozen L p l e) (a : C ↪ X) (b : F ↪ Y) :
    Projection (Slice L p X Y) (Level l C F) where
  proj := restrictTo l e a b
  mono := by
    intro u v h
    let K := known L u.val.1.1.first
    have le : castLevel K (flat u.val) ≤ castLevel K (flat v.val) :=
      ⟨⟨h.1.1.2,h.1.2⟩,h.2⟩
    exact (Level.projection (ok _ u.property) a b).mono le
  lift := by
    intro u v h
    obtain ⟨w,k,r⟩ := exact ok a b u v h
    exact ⟨w,k,r.le⟩

theorem pushed (ok : Frozen L p l e) (a : C ↪ X) (b : F ↪ Y)
    (u : Slice L p X Y) (v : Level l C F) :
    u.val ≤ atBase L u.val.1.1.first (Level.push (fun _ => ∅) e a b v) ↔
      (project ok a b).proj u ≤ v := by
  let K := known L u.val.1.1.first
  have j := Level.le_push_iff e a b (ok _ u.property) (castLevel K (flat u.val)) v
  refine ⟨fun h => j.mp ⟨⟨h.1.1.2,h.1.2⟩,h.2⟩,fun h => ?_⟩
  have g := j.mpr h
  exact ⟨⟨⟨le_rfl,g.1.1⟩,g.1.2⟩,g.2⟩

end Whole



namespace Whole
variable {D C F : Type} {l : Set D → RealCode} {e : D ↪ V}

theorem bits_pushed (ok : Frozen L p l e) (a : C ↪ X) (b : F ↪ Y)
    (v : Recipe (Level l C F)) (n : ℕ) (u : Slice L p X Y) :
    (pack (readsRaw L (Recipe.move (Level.push (fun _ => ∅) e a b) v))).bit n u.val ↔
      (Recipe.read v).bit n ((project ok a b).proj u) := by
  let d := Recipe.move (Level.push (fun _ => ∅) e a b) v
  let g (n : ℕ) : Value (Whole L X Y) :=
    Value.close fun r => ∃ s, (n,s) ∈ d ∧ r ≤ atBase L r.1.1.first s
  change (g (Cantor.pair (Cantor.unpair n).1 (Cantor.unpair n).2)).atCond u.val ↔ _
  rw [Cantor.pair_unpair]
  constructor
  · intro h s k
    obtain ⟨w,f,t⟩ := exact ok a b u s k
    obtain ⟨r,j,_,⟨⟨m,x⟩,hx,eq⟩,le⟩ := h w.val f
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    let z : Slice L p X Y := ⟨r,j.1.1.1.trans w.property⟩
    have m : z ≤ w := j
    exact ⟨_,((project ok a b).mono m).trans_eq t,x,hx,(pushed ok a b z x).mp le⟩
  · intro h s k
    let w : Slice L p X Y := ⟨s,k.1.1.1.trans u.property⟩
    have m : w ≤ u := k
    obtain ⟨r,j,x,hx,vx⟩ := h _ ((project ok a b).mono m)
    obtain ⟨z,f,t⟩ := exact ok a b w r j
    exact ⟨z.val,f,_,⟨(n,x),hx,rfl⟩,(pushed ok a b z x).mpr (t.le.trans vx)⟩

end Whole

end Continuum.Iteration.Prescribe
end
