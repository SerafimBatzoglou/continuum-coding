module

public import Continuum.BlockSyntax

/-!
# The exact existential test E on H(ω₃) and the original closed sentence

This file discharges the final formula parameter of Instance. The
forceability of the sufficient data is a separate proof obligation.
-/

@[expose] public section
namespace Continuum.Language
open Hereditary Addresses Assembly

namespace TestFormula
variable {Γ : Type 1} {C : Context Γ}

noncomputable def check (o : C.Ref (fun _ => O)) (c : C.Ref (fun _ => M))
    (d : C.Ref (fun _ => K)) (i : Γ → Mu) (I : C.Ref (fun γ => m (i γ))) :
    C.Code (fun γ => Test.E (i γ)) := by
  let t := C.last id
  let s := (C.bind id).last id
  let δ := ((C.bind id).bind id).last m
  let pres := Pattern.presentation (o.up id) t (fun z => i z.1) (I.up id)
  let omitTest := Block.omission (((o.up id).up id).up m) (((c.up id).up id).up m)
    (((d.up id).up id).up m) ((t.up id).up m) (s.up m) Prod.snd δ
  let all := (((Block.mu c).up id).up id).each omitTest
  apply (Context.any (Context.any ((pres.up id).and all))).congr
  intro γ
  constructor
  · rintro ⟨t,s,h,g⟩
    exact ⟨Pattern.seq t, Data.entries s,h,g⟩
  · rintro ⟨u,x,h,g⟩
    obtain ⟨t,rfl⟩ := Pattern.seq_surj u
    obtain ⟨s,rfl⟩ := Data.entries_surj x
    exact ⟨t,s,h,g⟩

open Instance

noncomputable def compiled : bits.Code (fun γ => Test.E γ.down) := by
  let c : bits.Ref (fun _ => M) := ⟨Bit.m,fun _ => rfl⟩
  let d : bits.Ref (fun _ => K) := ⟨Bit.k,fun _ => rfl⟩
  let i : bits.Ref (fun γ => m γ.down) := ⟨Bit.index,fun _ => rfl⟩
  let f := fun _ : ULift.{1} Mu => O
  exact (Decode.omega bits).use (check (bits.known f) (c.keep f) (d.keep f) ULift.down (i.keep f))

noncomputable def formula : Existential Bit := compiled.formula

theorem accurate : Accurate formula := fun i => compiled.correct ⟨i⟩

end TestFormula

namespace Original

noncomputable def sentence := Instance.sigma TestFormula.formula

theorem continuum (h : sentence.holds mem) :
    (2 ^ Cardinal.aleph0 : Cardinal.{0}) = Cardinal.aleph 3 :=
  Instance.continuum TestFormula.formula h

theorem holds {J : Type} (A : Verification.Tables)
    (r : Lambda → RealCode) (B : Verification.Trees A r)
    (N : Verification.Names r) (yes : ∀ i ∈ A.target, Verification.Marked i)
    (no : ∀ i, i ∉ A.target → Verification.Blocked i)
    (c : J → Cohen.AddReals Lambda) (dir : Directed (· ≥ ·) c) (sep : Cohen.Separated c) :
    sentence.holds mem :=
  Instance.holds TestFormula.accurate A r B N yes no c dir sep

end Original
end Continuum.Language
