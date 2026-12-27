import SingularAdaptRequests
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt.Apply
open Continuum Cardinal Language
variable {α : Type} {W : Type 1}
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open SmallName Internal Value
open Check (big cells)
open Sentence (Input Quiz Out args call core task compile sigma Prepared read call_comp checked
  read_value unique hit full value subset_shift)
open FiniteHeight.Template.Boolean (truth_sub list_truth)
open SmallName.Compiled (t_mem t_eq t_and t_neg)
open Continuum.Index (rank rank_lt ofOrd rank_ofOrd)
open Iteration.Final (Same)
variable {P : Type} [Preorder P] [Nonempty P] {p r : P} {q : Quiz → Obj P}
  {A : Built top book P}

variable {b x y w : Obj P} {i : Token}
open StationaryName (Name)

attribute [local irreducible] core

theorem uniqueAt (A : Built top book P) (z : Exact (see A)) (e : RightAt q p)
    (h : packed q) : (unique core q).atCond p := by
  unfold unique
  exact (imp_at ..).mpr fun _ l m =>
    single (x := q (.inl .x)) (y := q (.inl .y)) A z (e.down l)
      (h (.inl .b)) (h (.inl .w)) (h (.inl .v)) m.1 m.2


end Singular.Signal.Adapt.Apply
end
