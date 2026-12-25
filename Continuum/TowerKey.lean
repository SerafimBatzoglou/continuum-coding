module

public import Continuum.TowerSides
public import Continuum.Uniform

/-! # Selecting a key with the same existential test E at every height -/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Tower
open Cardinal

variable {m i : ℕ}

namespace Syntax
open Tuple Language Language.Assembly
variable {Γ : Type 1} {C : Context m Γ}

theorem first_eq : base 1 = ℵ₁ := by simp [base]

def mu : Points 1 ≃ Mu where
  toFun := Packing.lift first_eq.le
  invFun := Packing.lift first_eq.ge
  left_inv i := Continuum.Index.rank_inj (by simp)
  right_inv i := Continuum.Index.rank_inj (by simp)

def E (j : Points 1) := Test.E (mu j)

theorem test_iff (h : 2 ≤ m) (j : Points 1) :
    TestFormula.uniform.holdsAt (bitArgs (carrier (show 1 ≤ m by omega))
      (carrier h) (coord (show 1 ≤ m by omega) j)) ↔ E j := by
  have l : ℵ_ 3 ≤ base (m+1) := mono (i := 3) (by omega)
  let v := bitArgs (carrier (show 1 ≤ m by omega)) (carrier h)
    (coord (show 1 ≤ m by omega) j)
  let w := Existential.embed l ∘ bitArgs Hereditary.M Hereditary.K (atMu (mu j)).val
  have same : Subtype.val ∘ v = Subtype.val ∘ w := by
    funext x
    cases x with
    | m => exact congrArg (fun c : Cardinal.{0} => c.ord.toZFSet) first_eq
    | k => rfl
    | index =>
      apply congrArg Ordinal.toZFSet
      exact (Packing.lift_eq first_eq.le j).symm
  change TestFormula.uniform.inClass v ↔ Test.E (mu j)
  have cl : Closed (Height.At (base (m+1))) := by rw [← height]; exact closed m
  rw [← TestFormula.uniform_iff l, Existential.inClass_iff (closed m),
    Existential.inClass_iff cl, same]
  exact exists_congr fun x => and_congr (Iff.of_eq (congrFun (height m) x)) Iff.rfl

def test (h : 2 ≤ m) (c : Cards C) (j : Γ → Points 1)
    (t : C.Term (fun γ => coord (show 1 ≤ m by omega) (j γ))) :
    C.Code (fun γ => E (j γ)) := by
  let a := fun γ => coord (show 1 ≤ m by omega) (j γ)
  let b := (c 1 (by omega)).keep a
  let d := (c 2 h).keep a
  let f := bitArgs b.slot d.slot (C.known a).slot
  refine t.use ⟨TestFormula.uniform.rename f,fun γ => ?_⟩
  rw [Existential.holdsAt_rename]
  have eq : (C.given a).env γ ∘ f = bitArgs (carrier (show 1 ≤ m by omega))
      (carrier h) (a γ) := by
    funext i
    cases i with
    | m => exact b.valid γ
    | k => exact d.valid γ
    | index => rfl
  rw [eq]
  exact test_iff h (j γ)

def select (h : 2 ≤ m) (c : Cards C) {a : Γ → V m} (A : C.Ref a) :
    C.Code (fun γ => Selector E ((Codec.ordinal (mono (show 1 ≤ m by omega))).view (a γ))) := by
  have l : 1 ≤ m := by omega
  let o := Codec.ordinal (mono l)
  let x := C.last o.val
  let f := x.inside (A.up o.val)
  let D := C.bind o.val
  let q := fun (z : Γ × Points 1) (d : Bool) => E (tag (z.2,d))
  let v := fun z : Γ × Points 1 => digit (o.view (a z.1)) z.2
  let event : D.Bounded (fun z => v z = true) :=
    f.congr fun z => (digit_iff (o.view (a z.1)) z.2).symm
  let b (s : Bool) : D.Code (fun z => q z s) :=
    test h (Cards.up c o.val) (fun z => tag (z.2,s))
      (tagCode (C := D) l Prod.snd x.term s)
  let g := Context.byBit (v := v) (p := q) event b
  exact (Codec.domain (mono l) (c 1 l)).each g

end Syntax
end Continuum.FiniteHeight.Tower
end
