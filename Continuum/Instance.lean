module

public import Continuum.DecoderSyntax
public import Continuum.Verification

/-! # Guarded decoder and the remaining single bit test in the sentence -/

@[expose] public section
namespace Continuum.Language
open Hereditary Assembly
namespace Decode

def realCheck : Existential Dec :=
  .ex (.fromBounded ((Matrix.omega none).and (.subset (some Dec.real) none)))

noncomputable def guarded : Existential Dec :=
  (.fromBounded ((Matrix.subset Dec.key Dec.m).and (.ordinal Dec.index)) :
    Existential Dec).and (realCheck.and formula)

theorem guard_iff (a b x : H) :
    guarded.holds (decArgs M K a b x) ↔
      Checks.Subset mem a M ∧ Checks.Ord mem b ∧ Checks.Subset mem x O ∧
        formula.holds (decArgs M K a b x) := by
  have hr : realCheck.holds (decArgs M K a b x) ↔ Checks.Subset mem x O := by
    simp only [realCheck,Existential.holds_ex,Existential.holds_fromBounded,
      Matrix.eval_and,Matrix.eval_omega,Matrix.eval_subset,Matrix.add_none,Matrix.add_some]
    constructor
    · rintro ⟨o,ho,sub⟩
      rw [omega_eq ho] at sub
      exact sub
    · exact fun h => ⟨O,omega_valid,h⟩
  simp only [guarded,Existential.holds_and,Existential.holds_fromBounded,Matrix.eval_and,
    Matrix.eval_subset,Matrix.eval_ordinal,hr,and_assoc]
  rfl

theorem guarded_iff (a : Key) (b : Lambda) (x : RealCode) :
    guarded.holds (decArgs M K a.val (ordinals b).val (reals x).val) ↔
      Decoder.D (Assembly.unpack a) b x := by
  rw [guard_iff,formula_iff,and_iff_right a.property,and_iff_right (ordinals b).property,
    and_iff_right (reals x).property]

theorem all_inputs (a b x : H) :
    guarded.holds (decArgs M K a b x) ↔ ∃ (A : Key) (i : Lambda) (y : RealCode),
      A.val = a ∧ (ordinals i).val = b ∧ (reals y).val = x ∧ Decoder.D (Assembly.unpack A) i y := by
  constructor
  · intro h
    obtain ⟨ha,hb,hx,_⟩ := (guard_iff a b x).mp h
    let B : OrdInH := ⟨b,hb⟩
    let X : RealInH := ⟨x,hx⟩
    let i := ordinals.symm B
    let y := reals.symm X
    have ei : (ordinals i).val = b := congrArg Subtype.val (ordinals.apply_symm_apply B)
    have ey : (reals y).val = x := congrArg Subtype.val (reals.apply_symm_apply X)
    exact ⟨⟨a,ha⟩,i,y,rfl,ei,ey,(guarded_iff ⟨a,ha⟩ i y).mp (by rw [ei,ey]; exact h)⟩
  · rintro ⟨A,i,y,rfl,rfl,rfl,h⟩
    exact (guarded_iff A i y).mpr h

end Decode

namespace Instance
open Addresses

/-- The sole input formula required for the existential test, before
computing the two paired indices. -/
def Accurate (e : Existential Bit) : Prop :=
  ∀ i : Mu, e.holds (bitArgs M K (atMu i).val) ↔ Test.E i

noncomputable abbrev bits : Context (ULift.{1} Mu) :=
  ⟨Bit,fun i => bitArgs M K (m i.down)⟩

noncomputable def paired (e : Existential Bit) (s : Bool) : Existential Bit :=
  let i : bits.Ref (fun z => m z.down) := ⟨Bit.index,fun _ => rfl⟩
  let val := Addresses.tag ULift.down i.term s
  .ex (.and val.graph.formula (e.rename (bitArgs (some Bit.m) (some Bit.k) none)))

theorem paired_iff (e : Existential Bit) (s : Bool) (i : Mu) :
    (paired e s).holds (bitArgs M K (atMu i).val) ↔
      e.holds (bitArgs M K (atMu (Packing.tag (i,s))).val) := by
  let r : bits.Ref (fun z => m z.down) := ⟨Bit.index,fun _ => rfl⟩
  let val := Addresses.tag ULift.down r.term s
  let v := bitArgs M K (atMu i).val
  let arg := bitArgs (some Bit.m) (some Bit.k) none
  have eq (y : H) : Matrix.add v y ∘ arg = bitArgs M K y := by
    funext b
    cases b <;> rfl
  have eval (y : H) : val.graph.formula.holds (Matrix.add v y) ↔
      y = (atMu (Packing.tag (i,s))).val :=
    val.graph.correct (⟨i⟩,y)
  change (Existential.ex (val.graph.formula.and (e.rename arg))).holds v ↔ _
  simp only [Existential.holds_ex,Existential.holds_and,Existential.holds_rename,eval,eq]
  constructor
  · rintro ⟨y,rfl,hy⟩
    exact hy
  · exact fun h => ⟨_,rfl,h⟩

noncomputable def tests (e : Existential Bit) : Tests := ⟨paired e,Decode.guarded⟩

theorem correct {e : Existential Bit} (ok : Accurate e) :
    Correct (tests e) Packing.tag Decoder.D :=
  ⟨fun i s => (paired_iff e s i).trans (ok _),Decode.guarded_iff⟩

noncomputable def sigma (e : Existential Bit) := sentence (tests e)

theorem continuum (e : Existential Bit) (h : (sigma e).holds mem) :
    (2 ^ Cardinal.aleph0 : Cardinal.{0}) = Cardinal.aleph 3 :=
  implication _ h

theorem holds {J : Type} {e : Existential Bit} (ok : Accurate e)
    (A : Verification.Tables) (r : Lambda → RealCode) (B : Verification.Trees A r)
    (N : Verification.Names r) (yes : ∀ i ∈ A.target, Verification.Marked i)
    (no : ∀ i, i ∉ A.target → Verification.Blocked i)
    (c : J → Cohen.AddReals Lambda) (dir : Directed (· ≥ ·) c) (sep : Cohen.Separated c) :
    (sigma e).holds mem :=
  Verification.holds _ (correct ok) A r B N yes no c dir sep

end Instance
end Continuum.Language
