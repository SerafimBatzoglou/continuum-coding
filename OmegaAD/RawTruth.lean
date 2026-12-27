import OmegaAD.Raw

noncomputable section
open scoped Flypitch bSet
namespace OmegaAD.Logic
open Continuum Cardinal Language Value SmallName SmallName.Internal bSet
open Language.Matrix (add)

abbrev height := (ℵ₁ : Cardinal.{0}).ord

namespace Boolean
variable {P : Type} [Preorder P] [Nonempty P] {α β : Type}

def pts (P : Type) [Preorder P] [Nonempty P] := Coordinates.ord P height

abbrev world (v : Port → Obj P) : World where
  P := P
  inst := inferInstance
  unary R := (pts P).trace (v R)
  binary R x y := ((pts P).prod (pts P)).trace (v R) (x,y)

theorem lower (f : Raw α) (v : Port → Obj P) (h : v .height = ground P height)
    (g : Port → β) (e : α → β) (x : α → I) (u : β → Obj P)
    (G : ∀ R, u (g R) = v R) (E : ∀ i, u (e i) = below P height (x i)) :
    truth (f.lower g e) u = f.eval (world v) x := by
  induction f generalizing β with
  | eq i j => rw [Raw.lower,truth,E,E,Compiled.slot_eq]; rfl
  | lt i j => rw [Raw.lower,truth,E,E,Compiled.slot_mem]; rfl
  | mem R i => rw [Raw.lower,truth,G,E]; rfl
  | link R i j => rw [Raw.lower,truth_link,G,E,E]; rfl
  | neg f ih => rw [Raw.lower,truth,Raw.eval,ih g e x u G E]
  | and f l ih jh => rw [Raw.lower,truth,Raw.eval,ih g e x u G E,jh g e x u G E]
  | all f ih =>
    rw [Raw.lower,Compiled.ball (Compiled.mu P) u (g .height) _ ((G _).trans h),Raw.eval]
    apply iInf_congr
    intro a
    exact ih (some ∘ g) (Option.map e) (add x a) (add u (below P height a)) G (fun z => by cases z with
      | none => rfl
      | some i => exact E i)

theorem matrix (f : Raw Empty) (v : Port → Obj P) (h : v .height = ground P height) :
    truth f.matrix v = f.eval (world v) Empty.elim :=
  lower f v h id Empty.elim _ v (fun _ => rfl) (fun i => nomatch i)

end Boolean

namespace Literal
open FiniteHeight.Unified
abbrev V := ZFSet.{0}
def point (i : I) : V := (Index.rank i).toZFSet

theorem point_lt {i j : I} : point i ∈ point j ↔ i < j :=
  Ordinal.toZFSet_mem_toZFSet_iff.trans Index.rank_lt_rank

theorem point_inj : Function.Injective point := by
  intro i j e
  have s : ∀ a, a < i ↔ a < j := fun a => by rw [← point_lt,← point_lt,e]
  exact le_antisymm (le_of_not_gt fun h => lt_irrefl j ((s j).mp h))
    (le_of_not_gt fun h => lt_irrefl i ((s i).mpr h))

theorem inside (i : I) : point i ∈ height.toZFSet :=
  Ordinal.toZFSet_mem_toZFSet_iff.mpr (Index.rank_lt i)

theorem member {x : V} (h : x ∈ height.toZFSet) : ∃ i, x = point i := by
  obtain ⟨o,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
  exact ⟨Index.ofOrd _ l,by rw [point,Index.rank_ofOrd]⟩

abbrev world (v : Port → V) : World where
  P := Unit
  inst := inferInstance
  unary R i := const Unit (point i ∈ v R)
  binary R i j := const Unit (ZFSet.pair (point i) (point j) ∈ v R)

theorem lower {α β : Type} (f : Raw α) (v : Port → V) (h : v .height = height.toZFSet)
    (g : Port → β) (e : α → β) (x : α → I) (u : β → V)
    (G : ∀ R, u (g R) = v R) (E : ∀ i, u (e i) = point (x i)) :
    (f.lower g e).eval belongs u ↔ (f.eval (world v) x).atCond () := by
  induction f generalizing β with
  | eq i j => rw [Raw.lower,Matrix.eval_eq,E,E,point_inj.eq_iff]; rfl
  | lt i j => rw [Raw.lower,Matrix.eval_mem,E,E]; exact point_lt
  | mem R i => rw [Raw.lower,Matrix.eval_mem,G,E]; rfl
  | link R i j =>
    rw [Raw.lower,Matrix.eval_link,G,E,E]
    simp only [Checks.Link,pair_iff,exists_eq_right]
    rfl
  | neg f ih =>
    rw [Raw.lower,Matrix.eval_neg,ih g e x u G E,Raw.eval]
    exact ⟨fun t _ _ => t, fun t => t () le_rfl⟩
  | and f l ih jh =>
    rw [Raw.lower,Matrix.eval_and,ih g e x u G E,jh g e x u G E,Raw.eval,inf_at]
  | all f ih =>
    rw [Raw.lower,Matrix.eval_all,G,h,Raw.eval,all_at]
    have L (a : I) := ih (some ∘ g) (Option.map e) (add x a) (add u (point a))
      G (fun z => by cases z with
        | none => rfl
        | some i => exact E i)
    constructor
    · exact fun d i => (L i).mp (d _ (inside i))
    · intro d y hy
      obtain ⟨i,rfl⟩ := member hy
      exact (L i).mpr (d i)

theorem matrix (f : Raw Empty) (v : Port → V) (h : v .height = height.toZFSet) :
    f.matrix.eval belongs v ↔ (f.eval (world v) Empty.elim).atCond () :=
  lower f v h id Empty.elim _ v (fun _ => rfl) (fun i => nomatch i)
end Literal
end OmegaAD.Logic
