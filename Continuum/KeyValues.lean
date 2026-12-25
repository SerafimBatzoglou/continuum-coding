import Continuum.HeightBinders

/-! # Evaluating the guarded selector inside the finite decoder -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
open Tower Tower.Syntax Iteration.Final BooleanTest
variable {i n : ℕ} {ρ : Cardinal.{0}}

open Language.Assembly

theorem at_level (cap : Collects (ℵ_ 2) P) (h : 2 ≤ m) (j : Mu) :
    cert (base m) (Compiled.args P j) TestFormula.uniform = BooleanTest.Eval.test P j := by
  have sm : (ℵ_ 2 : Cardinal.{0}) ≤ base m := mono h
  rw [← cert_eq _ (aleph0_le_aleph _) (cap.mono sm),← BooleanTest.Eval.remove_rep,
    ← Compiled.test_in_V_of_bound cap]
  exact (guard_in (Compiled.args P j) TestFormula.formula Bit.k rfl Packing.bk cap _
    (fun x g => top_unique fun q _ => g.in_domain Packing.bk cap sm q)).trans
    (guard_in (Compiled.args P j) TestFormula.formula Bit.k rfl Packing.bk cap _
      (fun _ _ => rfl)).symm

theorem index_arg (i : Points 1) : pointAt P i = ground P (indexOrd (Tower.Syntax.mu i)) := by
  rw [at_rank]
  exact congrArg (ground P) (Packing.lift_eq first_eq.le i).symm

theorem test_value (cap : Collects (ℵ_ 2) P) (h : 2 ≤ m) {c : Cards C} (s : Levels c v)
    {j : Γ → Points 1} {t : C.Term (fun γ => coord (show 1 ≤ m by omega) (j γ))}
    {k : Points 1} (u : ∀ p, Computes t v (pointAt P k) p) :
    cert (base m) v (Tower.Syntax.test h c j t).formula =
      BooleanTest.Eval.test P (Tower.Syntax.mu k) := by
  let a := fun γ => coord (show 1 ≤ m by omega) (j γ)
  let f := bitArgs ((c 1 (by omega)).keep a).slot ((c 2 h).keep a).slot (C.known a).slot
  have e : add v (pointAt P k) ∘ f = Compiled.args P (Tower.Syntax.mu k) := by
    funext i
    cases i with
    | m =>
      exact (s 1 (by omega)).trans
        (congrArg (fun ρ : Cardinal.{0} => ground P ρ.ord) first_eq)
    | k => exact s 2 h
    | index => exact index_arg k
  apply Value.ext
  intro p
  simp only [Tower.Syntax.test]
  rw [(u p).use]
  change (cert _ _ (TestFormula.uniform.rename f)).atCond _ ↔ _
  rw [cert_rename,e,at_level cap h]

theorem select_value (cap : Collects (ℵ_ 2) P) (h : 2 ≤ m) {c : Cards C} (s : Levels c v)
    (A : C.Ref a) :
    cert (base m) v (Tower.Syntax.select h c A).formula =
      selectKey ((Tower.Full.points P 1).trace (v A.slot)) := by
  let l : 1 ≤ m := by omega
  let e := (Codec.ordinal (mono l)).val
  unfold Tower.Syntax.select
  rw [each (cap.mono (mono h)) _ _ (mono l) (s 1 l),selectKey]
  apply iInf_congr
  intro k
  erw [by_bit (C := C.bind e) (v := add v (pointAt P k))]
  apply congrArg (reads ((Tower.Full.points P 1).trace (v A.slot) k))
  funext b
  exact test_value cap h (s.up e (pointAt P k)) (j := fun z => Tower.tag (z.2,b))
    (fun p => tag_value (x := Prod.snd) l
      (at_point (v := add v (pointAt P k)) l Prod.snd (C.last e) rfl p) b)

end Continuum.FiniteHeight.Values
end
