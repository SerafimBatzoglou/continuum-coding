import SingularAdaptGraph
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
open Literal (test someIn implies signed entry listed numberTerm fixed totalM together allPairs branch onLevel allNodes after eventual initialM gap nextM emptyM readM witness fit pairing relate row column total chooseBit compareM orderM report points withMap locateM low goes CoversLevels Consistent toThrough node request bits pairM edgesM walk cells forBit output verify graph signed_truth member_sign two_imp four_imp guarded le_test natural_test or_eq eq_test or_test left_at right_at node_has)

theorem big : ℵ₀ ≤ top := infTop
theorem enough : ℵ₁ ≤ top := firstLe.trans (priorWidth.trans room.le)

abbrev eval (g : α → Obj P) (f : Existential α) := cert top g f

theorem test_eq (f : Mat α) : eval g (Literal.test f) = truth f g :=
  cert_fromBounded _ big _

theorem and_eq (f h : Existential α) : eval g (f.and h) = eval g f ⊓ eval g h :=
  cert_and _ big _ _

theorem imp_eq (f : Mat α) (h : Existential α) :
    eval g (implies f h) = truth f g ⟹ eval g h := by
  unfold implies eval Literal.test
  rw [cert_or,cert_fromBounded _ big,truth,imp]

theorem ex_eq (f : Existential (Option α)) :
    eval g (.ex f) = ⨆ x : Candidates top P, eval (add g x.val) f :=
  cert_ex _ big _

structure Runs (a : Ordinal.{0}) (e : I → Ordinal.{0}) : Prop where
  size : a.card ≤ top
  typed : ∀ i, e i < a
  onto : ∀ b < a, ∃ i, e i = b

variable {e : I → Ordinal.{0}}

theorem Runs.family (r : Runs a e) (P : Type) [Preorder P] [Nonempty P] :
    ∃ f : I → a.ToType, Function.Surjective f ∧
      ∀ i, Internal.below P a (f i) = ground P (e i) := by
  let f (i : I) := Ordinal.ToType.mk (o := a) ⟨e i,r.typed i⟩
  refine ⟨f,?_,fun i => ?_⟩
  · intro y
    obtain ⟨n,h⟩ := r.onto y.toOrd.val y.toOrd.property
    refine ⟨n,Ordinal.ToType.mk.symm.injective (Subtype.ext ?_)⟩
    simpa only [f,OrderIso.symm_apply_apply] using h
  simp only [f,Internal.below,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply]

theorem Runs.all (r : Runs a e) (cap : CollectsAt top P) (h : g i = ground P a)
    (f : Existential (Option α)) :
    eval g (.all i f) = ⨅ u, eval (add g (ground P (e u))) f := by
  obtain ⟨b,s,t⟩ := r.family P
  have m : Packed top (g i) := by rw [h]; exact Packed.ground_packed big _ r.size
  unfold eval
  rw [cert_all_family_at _ big cap _ _ _ (h.trans (ground_eq ..)) m,← s.iInf_comp]
  simp only [t]

theorem Runs.some (r : Runs a e) (h : g i = ground P a)
    (f : Existential (Option α)) :
    eval g (someIn i f) = ⨆ u, eval (add g (ground P (e u))) f := by
  obtain ⟨b,s,t⟩ := r.family P
  have m : Packed top (g i) := by rw [h]; exact Packed.ground_packed big _ r.size
  unfold eval someIn Literal.test
  rw [cert_someOf _ big _ _ _ (h.trans (ground_eq ..)) m,← s.iSup_comp]
  simp only [t]

theorem ranks {ρ : Cardinal.{0}} (l : ρ ≤ top) : Runs ρ.ord (@rank ρ) :=
  ⟨(card_ord _).le.trans l,rank_lt,fun _ h => ⟨ofOrd _ h,rank_ofOrd h⟩⟩

theorem nats : Runs Ordinal.omega0 (fun n : ℕ => (n : Ordinal.{0})) :=
  ⟨Ordinal.card_omega0.le.trans big,Ordinal.natCast_lt_omega0,fun _ h => by
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp h
    exact ⟨n,rfl⟩⟩

theorem initial (h : a.card ≤ top) : Runs a (fun x : Iio a => x.val) :=
  ⟨h,fun x => x.property,fun x l => ⟨⟨x,l⟩,rfl⟩⟩

end Singular.Signal.Adapt.Check
end
