import SingularAdaptCheckEventual
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt.Check
open Continuum Cardinal Value Set SmallName Internal Language
open Language.Matrix (add)
open Continuum.Index (rank rank_lt ofOrd rank_ofOrd rank_inj)
open BooleanTest (lit)
local notation "Ix" => Continuum.Index
local notation "H₁" => Continuum.Index ℵ₁
local notation "Mat" => Language.Matrix
variable {P : Type} [Preorder P] [Nonempty P] {α β : Type} {I : Type*} {g : α → Obj P}
    {p q : P} {a b : Ordinal.{0}} {i j : α}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Address (box edgeM)
open Diagram (Present number)
open Literal (test someIn implies signed entry listed numberTerm fixed totalM together allPairs branch onLevel allNodes after eventual initialM gap nextM emptyM readM witness fit pairing relate row column total chooseBit compareM orderM report points withMap locateM low goes CoversLevels Consistent toThrough node request pairM edgesM walk forBit output verify graph signed_truth member_sign two_imp four_imp guarded le_test natural_test eq_test or_test left_at right_at node_has)

variable {A : Built top book P}
  {c : Fin 3 → α}

open FiniteHeight (base)

theorem level_mem (p : P) :
    (ground P a ∈ᴮ levels P).atCond p ↔ ∃ n : ℕ, a = (level n).ord := by
  rw [levels,family_mem]
  constructor
  · intro e
    obtain ⟨_,_,n,u⟩ := e p le_rfl
    exact ⟨n,point_value u⟩
  rintro ⟨n,rfl⟩ q _
  exact ⟨q,le_rfl,n,eq_refl _ _⟩

structure Params (g : α → Obj P) (c : Fin 3 → α) (s k : α) : Prop where
  correct : LevelsAt g c
  table : g s = levels P
  last : g k = ground P top.ord

variable {s k d : α}

theorem Params.up (e : Params g c s k) (u : Obj P) :
    Params (add g u) (some ∘ c) (some s) (some k) :=
  ⟨addLevels e.correct u,e.table,e.last⟩

theorem initial_iff (e : Params g c s k) (_l : a ≤ top.ord) (h : g d = ground P a) (p : P) :
    (truth (initialM (c 0) s k d) g).atCond p ↔ Initial a := by
  have m (p : P) : (truth (Language.Matrix.mem d s) g).atCond p ↔ ∃ n, a = (level n).ord := by
    rw [truth,h,e.table,level_mem]
  rw [initialM,truth_or,truth_or,Initial]
  exact or_test (natural_test h (zero e.correct)) (or_test m (eq_test h e.last)) p

end Singular.Signal.Adapt.Check
end
