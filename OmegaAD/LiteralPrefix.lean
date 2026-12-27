import OmegaAD.BooleanPrefix

/-! Ordinary evaluation on ZFSet, including arbitrary arguments off the domain. -/
noncomputable section
namespace OmegaAD.Logic.Literal
open Continuum Value Language
variable {f : Clause}

def write (A : Forcing.Name Unit) : V :=
  ZFSet.range fun i : {i : I // (A i).atCond ()} => point i.val

def trace (X : V) : Forcing.Name Unit := fun i => const Unit (point i ∈ X)

theorem trace_write (A : Forcing.Name Unit) : trace (write A) = A := by
  funext i
  apply Value.ext
  rintro ⟨⟩
  change point i ∈ write A ↔ _
  rw [write,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨j,h⟩,g⟩
    exact point_inj g ▸ h
  · exact fun h => ⟨⟨i,h⟩,rfl⟩

theorem subset_write (A : Forcing.Name Unit) : Checks.Subset belongs (write A) height.toZFSet := by
  intro z h
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp h
  exact inside i.val

def graph (R : I → I → Prop) : V :=
  ZFSet.range fun z : {z : I × I // R z.1 z.2} =>
    ZFSet.pair (point z.val.1) (point z.val.2)

theorem graph_iff (R : I → I → Prop) (x y : I) :
    ZFSet.pair (point x) (point y) ∈ graph R ↔ R x y := by
  rw [graph,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨a,b⟩,h⟩,e⟩
    obtain ⟨k,l⟩ := ZFSet.pair_inj.mp e
    change point a = point x at k
    change point b = point y at l
    obtain rfl := point_inj k
    obtain rfl := point_inj l
    exact h
  · exact fun h => ⟨⟨(x,y),h⟩,rfl⟩

def args (b : Pack Unit) : Aux → V
  | .left => graph leftRel
  | .right => graph rightRel
  | .y => write b.Y
  | .odds => write b.odds
  | .jump => write b.jump
  | .finite => write b.finite

abbrev input (A : V) (u : Aux → V) := world (fill height.toZFSet A u)

theorem exact_pack (X : V) (b : Pack Unit) : (input X (args b)).pack = b := by
  change Pack.mk (trace (write b.Y)) (trace (write b.odds))
    (trace (write b.jump)) (trace (write b.finite)) = b
  simp only [trace_write]

theorem exact_graph (X : V) (b : Pack Unit) : (input X (args b)).guard = ⊤ := by
  apply correct
  · exact fun x y => Value.ext fun _ => graph_iff leftRel x y
  · exact fun x y => Value.ext fun _ => graph_iff rightRel x y

theorem holds_iff (d : Compiled f) (X : V) :
    d.universal.holds height.toZFSet X ↔
    Checks.Subset belongs X height.toZFSet ∧ (applyClause f (trace X)).atCond () := by
  let W := input X
  have e (u) : d.universal.body.eval belongs (fill height.toZFSet X u) ↔
      Checks.Subset belongs X height.toZFSet ∧
        ((W u).guardᶜ ⊔ f (trace X) (W u).pack).atCond () := by
    rw [Compiled.universal,Matrix.eval_and,Matrix.eval_subset]
    apply and_congr Iff.rfl
    exact (matrix d.body.guarded.raw (fill height.toZFSet X u) rfl).trans
      (iff_of_eq (congrArg (fun v : Value Unit => v.atCond ()) (d.test (W u))))
  rw [← universal_eq (fun u => (W u).guard) (fun u => (W u).pack) (trace X) f
    (fun b => ⟨args b,exact_pack X b,exact_graph X b⟩),all_at]
  constructor
  · intro h
    exact ⟨((e (fun _ => X)).mp (h _)).1,fun u => ((e u).mp (h u)).2⟩
  · exact fun h u => (e u).mpr ⟨h.1,h.2 u⟩

theorem holds_write (d : Compiled f) (A : Forcing.Name Unit) :
    d.universal.holds height.toZFSet (write A) ↔ (applyClause f A).atCond () := by
  rw [holds_iff,trace_write]
  exact and_iff_right (subset_write _)

end OmegaAD.Logic.Literal
