import OmegaAD.Consequences

/-! The direct theorem ccc_endpoint is independent of the proper
iteration and of its preservation inputs. Both answers are evaluated
over the respective coding ground, with preparation verified by steps. -/
noncomputable section
namespace OmegaAD
open Continuum Cardinal Logic Forcing SmallName OmegaAD.Tree Prepare

def LiteralDefinition : Prop :=
  Fintype.card Aux = 6 ∧
  ∀ (on : Bool) (X : ZFSet.{0}),
    (∀ u : Aux → ZFSet.{0}, (formula on).body.eval (· ∈ ·)
      (fill (ℵ₁ : Cardinal.{0}).ord.toZFSet X u)) ↔
      (∀ z ∈ X, z ∈ (ℵ₁ : Cardinal.{0}).ord.toZFSet) ∧
      (familyValue (valid Tree.tests) on (Literal.trace X)).atCond ()

def RefinedModel : Prop :=
  ∃ (e : Table) (T : I → Ground) (f : Paint), FS.GroundCC e T ∧ Paints e T f ∧
  ∃ B, CS.Cofinal B ∧ CS.Output e T (bits e T f) B ∧
    let _ := (CS.iterate e T B).last
    Further e (bits e T f) CS.Final

theorem refinement (as22 : Tail.AS22) (as61 : AS61) (it : CS.Preservation)
    (ch : CH) (g : GCH1) (guessing : Moore.Iteration.Ground.Add.Diamond Unit) :
    RefinedModel := by
  obtain ⟨_,m⟩ := read_guess guessing
  obtain ⟨e,T,f,_,a,b,B,co,o⟩ := CS.coding as22 as61 it ch g m
  let _ := (CS.iterate e T B).last
  exact ⟨e,T,f,a,b,B,co,o,further o.2.2.2.2⟩

def PreparationSteps : Prop :=
  Adjusted ℵ₀ ∧ (CH → Adjusted ℵ₁ ∧ Guessed ∧
    Moore.Common.powerSetSize Second ℵ₀ ℵ₁ = ⊤ ∧
    Moore.Common.powerSetSize Second ℵ₁ (ℵ_ 2) = ⊤)

theorem answer (as22 : Tail.AS22) (as61 : AS61) :
    LiteralDefinition ∧ PreparationSteps ∧
    (Moore.Iteration.Ground.Add.Diamond Unit → ∃ S, DirectModel S) ∧
    (CS.Preservation → CH → GCH1 → Moore.Iteration.Ground.Add.Diamond Unit → RefinedModel) :=
  ⟨⟨six,inV⟩,⟨first.1,fun h => ⟨(second h).1,guess h,(second h).2.1,(second h).2.2.1⟩⟩,
    coding_unit as22 as61,refinement as22 as61⟩

end OmegaAD
