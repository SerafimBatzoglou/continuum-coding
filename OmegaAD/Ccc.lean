import OmegaAD.NoDiamond

/-! Direct answer and preparation at the Boolean forcing boundary.
Preparation and coding are step theorems, interpreted in the ground of
the respective step. In particular diamond is read in the coding ground. -/
noncomputable section
namespace OmegaAD
open Continuum Cardinal FS OmegaAD.Tree
open Moore.Common (diamondValue)
open Prepare

def DirectModel (S : Rules) : Prop :=
  (∃ e C, FS.Output e C S) ∧ Model.Both (Final S) ∧
  diamondValue (Final S) = ⊥ ∧
  (∀ δ, δ.IsInaccessible → Below (Final S) δ)

theorem coding (as22 : Tail.AS22) (as61 : AS61) {D : I → Bits} (g : Diamond D) :
    ∃ (e : Table) (T : I → Ground) (f : Paint), e.guess = D ∧ GroundCC e T ∧ Paints e T f ∧
      ∃ (book : J → Book) (S : Rules), Cofinal book ∧ Planned (tasks e T (list book)) S ∧
        FS.Output e (bits e T f) S ∧ DirectModel S := by
  obtain ⟨e,T,f,w,u,v,b,S,k,h,z⟩ := direct as22 as61 g
  exact ⟨e,T,f,w,u,v,b,S,k,h,z,⟨_,_,z⟩,Model.both z,
    Model.no_diamond z.chain z.realLower,fun _ d => stays d (z.large.small _ d).order⟩

theorem coding_unit (as22 : Tail.AS22) (as61 : AS61)
    (g : Moore.Iteration.Ground.Add.Diamond Unit) : ∃ S, DirectModel S := by
  obtain ⟨_,h⟩ := read_guess g
  obtain ⟨_,_,_,_,_,_,_,S,_,_,_,r⟩ := coding as22 as61 h
  exact ⟨S,r⟩

theorem ccc_endpoint (as22 : Tail.AS22) (as61 : AS61) :
    Adjusted ℵ₀ ∧ (CH → Adjusted ℵ₁ ∧ Guessed) ∧
      (Moore.Iteration.Ground.Add.Diamond Unit → ∃ S, DirectModel S) :=
  ⟨first.1,fun ch => ⟨(second ch).1,guess ch⟩,coding_unit as22 as61⟩

end OmegaAD
