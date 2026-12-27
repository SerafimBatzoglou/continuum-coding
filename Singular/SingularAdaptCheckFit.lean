import SingularAdaptCheckWitness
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

variable {s k d x y L : α} {w u : Diagram.O}

theorem fit_eq (A : Built top book P) (e : Params g c s k)
    (l : w ≤ top.ord) (hx : g x = ground P a) (hd : g d = ground P w) :
    (eval g (Literal.fit c s k L x d)).atCond p ↔
    ∀ q ≤ p, ∃ r ≤ q, Fits (see A) (Literal.listed (g L)) (Literal.listed (g L) a) w r := by
  have uno (t : P) := read_value (p := t) (L := L) A e.correct hx hx hx hx
  have first (t : P) := empty_iff hd l t
  have mid (t : P) : (truth (Language.Matrix.eq d (c 0)) g).atCond t ↔
      w = (ℵ₀).ord := by rw [eq_test hd (zero e.correct),ord_aleph0]
  have last (t : P) := eq_test hd e.last t
  simp only [Literal.fit,or_eq,and_eq,test_eq]
  constructor
  · intro v q h
    obtain ⟨r,m,z|u⟩ := v q h
    · exact ⟨r,m,.inl ⟨(first r).mp z.1,(uno r _ _).mp z.2⟩⟩
    obtain ⟨t,k',z|j⟩ := u r le_rfl
    · exact ⟨t,k'.trans m,.inr (.inl ⟨(mid t).mp z.1,(uno t _ _).mp z.2⟩)⟩
    obtain ⟨y,n,z|f⟩ := j t le_rfl
    · exact ⟨y,n.trans (k'.trans m),.inr (.inr (.inl ⟨(last y).mp z.1,(uno y _ _).mp z.2⟩))⟩
    obtain ⟨b,o,g'⟩ := (witness_iff A e l hx hd).mp f y le_rfl
    exact ⟨b,o.trans (n.trans (k'.trans m)),.inr (.inr (.inr g'))⟩
  intro v
  apply Value.regular
  intro q h
  obtain ⟨r,m,z⟩ := v q h
  refine ⟨r,m,?_⟩
  rcases z with ⟨u,b⟩|⟨u,b⟩|⟨u,b⟩|⟨y,t,b⟩
  · exact left_at ⟨(first r).mpr u,(uno r _ _).mpr b⟩
  · exact right_at (left_at ⟨(mid r).mpr u,(uno r _ _).mpr b⟩)
  · exact right_at (right_at (left_at ⟨(last r).mpr u,(uno r _ _).mpr b⟩))
  exact right_at (right_at (right_at
    ((witness_iff A e l hx hd).mpr (fun v m => ⟨v,le_rfl,y,t,b.down m⟩))))

end Singular.Signal.Adapt.Check
end
