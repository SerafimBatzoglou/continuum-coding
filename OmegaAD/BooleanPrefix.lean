import OmegaAD.Universal

noncomputable section
open scoped Flypitch bSet
namespace OmegaAD.Logic.Boolean
open Continuum Value Language SmallName SmallName.Internal bSet
variable {P : Type} [Preorder P] [Nonempty P] {f : Clause}

def graph (P : Type) [Preorder P] [Nonempty P] (R : I → I → Prop) : Obj P :=
  ((pts P).prod (pts P)).write (fun xy => const P (R xy.1 xy.2))

def args (b : Pack P) : Aux → Obj P
  | .left => graph P leftRel
  | .right => graph P rightRel
  | .y => (pts P).write b.Y
  | .odds => (pts P).write b.odds
  | .jump => (pts P).write b.jump
  | .finite => (pts P).write b.finite

abbrev input (X : Obj P) (u : Aux → Obj P) :=
  world (fill (ground P height) X u)

theorem exact_pack (X : Obj P) (b : Pack P) :
    (input X (args b)).pack = b := by
  change Pack.mk ((pts P).trace ((pts P).write b.Y)) ((pts P).trace ((pts P).write b.odds))
    ((pts P).trace ((pts P).write b.jump)) ((pts P).trace ((pts P).write b.finite)) = b
  simp only [Coordinates.trace_write]

theorem exact_graph (X : Obj P) (b : Pack P) :
    (input X (args b)).guard = ⊤ := by
  apply correct
  · intro x y
    exact congrFun (((pts P).prod (pts P)).trace_write
      (fun xy => const P (leftRel xy.1 xy.2))) (x,y)
  · intro x y
    exact congrFun (((pts P).prod (pts P)).trace_write
      (fun xy => const P (rightRel xy.1 xy.2))) (x,y)

theorem truth_at (d : Logic.Compiled f) (X : Obj P) :
    d.universal.truth (ground P height) X =
      (X ⊆ᴮ ground P height) ⊓ applyClause f ((pts P).trace X) := by
  let W := input X
  have eq (u : Aux → Obj P) :
      truth d.universal.body (fill (ground P height) X u) =
      (X ⊆ᴮ ground P height) ⊓ ((W u).guardᶜ ⊔ f ((pts P).trace X) (W u).pack) := by
    rw [Logic.Compiled.universal,truth]
    apply congrArg₂ (· ⊓ ·)
    · rw [Language.Matrix.subset,truth,subset_unfold']
      rfl
    · exact (Boolean.matrix d.body.guarded.raw (fill (ground P height) X u) rfl).trans
        (d.test (W u))
  rw [PiOne.truth]
  simp only [eq]
  rw [← inf_iInf]
  exact congrArg (_ ⊓ ·) (universal_eq (fun u => (W u).guard) (fun u => (W u).pack)
    ((pts P).trace X) f fun b => ⟨args b,exact_pack X b,exact_graph X b⟩)

theorem truth_name (d : Logic.Compiled f) (A : Forcing.Name P) :
    d.universal.truth (ground P height) ((pts P).write A) = applyClause f A := by
  rw [truth_at,Coordinates.trace_write,ground_eq]
  change ((pts P).write A ⊆ᴮ SmallName.family (pts P).point) ⊓ _ = _
  rw [Coordinates.contained,top_inf_eq]

end OmegaAD.Logic.Boolean
