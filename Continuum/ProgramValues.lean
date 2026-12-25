import Continuum.SideSlots
import Continuum.SupplyValues
import Continuum.KeyValues

/-! # The complete recursive graph on arbitrary Boolean inputs -/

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
open Tower Tower.Syntax StationaryName Iteration.Final
variable {n i : ℕ}

variable {C : Context (n+1) Γ} {v : C.Slot → Obj P}
    {c : Cards C} {T : Γ → Tab (n+1)} {j : Γ → Index (n+1)}
    {w : C.Term (fun γ => idx (j γ))} {J : Index (n+1)}
    {d : Γ → Bool} {a : Γ → V (n+1)}

theorem some_key (l : 1 ≤ m) (F : (Points 1 → Value P) → Value P) :
    (⨆ x : Candidates (base m) P, (x.val ⊆ᴮ ground P (base 1).ord) ⊓
      F ((Tower.Full.points P 1).trace x.val)) = ⨆ f, F f := by
  refine le_antisymm (iSup_le fun x => inf_le_right.trans (le_iSup _ _)) ?_
  apply iSup_le
  intro f
  let A := Tower.Full.points P 1
  have sm := A.packed_write (Tower.inf m) ((mk_ord_toType _).le.trans (mono l))
    (packed_point (mono l)) f
  refine le_iSup_of_le (⟨_,sm⟩ : Candidates (base m) P) ?_
  change F f ≤ (A.write f ⊆ᴮ Template.Boolean.topSet P 1) ⊓ F (A.trace (A.write f))
  rw [Template.Boolean.top_family,A.contained,A.trace_write,top_inf_eq]

theorem program_value (cl : AllPoints P) (cap : Collects (ℵ_ 2) P) (h : 2 ≤ n+1)
    (s : Levels c v) (f : ∀ p, Computes w v (pointAt P J) p)
    (X : C.Ref a) (D : C.Ref (fun γ => Tower.Syntax.bit (n+1) (d γ))) :
    SmallName.cert (base (n+1)) v (program h c j w X d D).formula =
      Tower.Eval.graph P J ((Tower.Full.points P (n+1)).trace (v X.slot))
        (truth (bitCode d D).formula v) := by
  have l : 1 ≤ n+1 := by omega
  let R := Tables.Rep (le_refl (base (n+1)))
  let A := C.last id
  let t : Cards (C.bind id) := fun i e => (c i e).up id
  let Q := Tables.Named.fresh (C.bind id) (le_refl (base (n+1)))
  let Y := (Tower.Full.points P (n+1)).trace (v X.slot)
  let b := truth (bitCode d D).formula v
  rw [← Tower.Full.graph_eq,Tower.Full.graph,Coordinates.existsRel_eq,← some_key l]
  rw [program,Context.Code.congr,Context.any,cert_ex _ (Tower.inf (n+1))]
  apply iSup_congr
  intro u
  let V' := add v u.val
  let y := (Tower.Full.points P 1).trace u.val
  have t' : Levels t V' := fun i e => s i e
  rw [Context.Code.and,cert_and _ (Tower.inf (n+1)),Context.Bounded.code,
    cert_fromBounded _ (Tower.inf (n+1)),Context.Ref.subset,Template.Boolean.truth_sub]
  refine congrArg₂ (fun x y : Value P => x ⊓ y) ?_ ?_
  · exact congrArg (fun z => u.val ⊆ᴮ z) (s 1 l)
  rw [Context.Code.and,cert_and _ (Tower.inf (n+1)),Tower.Full.keyTest_eq,
    Tower.Full.allCells,Coordinates.ternary_eq]
  refine congrArg₂ (fun x y : Value P => x ⊓ y) (select_value cap h t' A) ?_
  apply some_table (v := V') le_rfl (t _ le_rfl) _ (s _ le_rfl)
    (fun Z => Tower.Full.tables y n Z ⊓ Tower.Full.marked Z J Y b)
  intro M N
  let V'' := add (add V' M.val) N.val
  have t'' := t'.extend R M.val N.val
  have eq : tableTrace Q V'' = pairCells (n+1) M.val N.val := fresh_table _ _ _ _ _
  rw [Context.Code.and,cert_and _ (Tower.inf (n+1)),← inf_assoc,Tower.Full.marked_eq,← eq]
  have left := supply_value cl (cap.mono (mono h)) le_rfl t'' (A.extend R) Q
  have right := sides_value cl (cap.mono (mono h)) t'' Q (j := fun z => j z.1.1) (J := J)
    (w := (w.up id).extend R) (fun p => ((f p).up id u.val).extend R M.val N.val)
    ((X.up id).extend R) (d := fun z => d z.1.1)
    (bitCode (C := (C.bind id).extend R) (fun z => d z.1.1) ((D.up id).extend R))
  exact congrArg₂ (· ⊓ ·) left right


end Continuum.FiniteHeight.Values
end
