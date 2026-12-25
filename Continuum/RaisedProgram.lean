import Continuum.RaisedBranchExact

/-! # Evaluation of the complete recursive program on arbitrary input names -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)
open Preparation
open Preparation.Batch (width infinite height_le)
open Values (pointAt at_rank Reads reads_lex)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
open Iteration.Final BooleanTest
variable {i n : ℕ} {ρ : Cardinal.{0}}


open Set StationaryName
open Values (at_all at_ex guard_sup guard_inf)
variable {κ μ : Cardinal.{0}}

open Batch.Grove (Bits Proper Branch)
open Tower Tower.Syntax

variable {C : Context (n+1) Γ} {v : C.Slot → Obj P}
    {c : Cards C} {T : Γ → Tab (n+1)} {j : Γ → Index (n+1)}
    {w : C.Term (fun γ => idx (j γ))} {J : NodeAt (n+2)}
    {d : Γ → Bool} {a : Γ → V (n+1)}

theorem program_value (cap : CollectsAt (width (n+1)) P) (h : 2 ≤ n+1)
    (s : Levels c v) (f : ∀ p, Computes w v (pointAt P J) p)
    (X : C.Ref a) (D : C.Ref (fun γ => Tower.Syntax.bit (n+1) (d γ))) :
    SmallName.cert (width (n+1)) v (program h c j w X d D).formula =
      ⨆ u : Candidates (width (n+1)) P, (u.val ⊆ᴮ ground P (Batch.height 1).ord) ⊓
        (SmallName.cert (width (n+1)) (add v u.val)
          (Tower.Syntax.select h (C := C.bind id) (fun i e => (c i e).up id) (C.last id)).formula ⊓
        ⨆ Z, encodedTables ((Coordinates.ord P (Batch.height 1).ord).trace u.val) n Z ⊓
          sideTest Z J ((Coordinates.ord P (Batch.height (n+1)).ord).trace (v X.slot))
            (truth (bitCode d D).formula v)) := by
  have l : 1 ≤ n+1 := by omega
  let R := Tables.Rep (le_refl (base (n+1)))
  let A := C.last id
  let t : Cards (C.bind id) := fun i e => (c i e).up id
  let Q := Tables.Named.fresh (C.bind id) (le_refl (base (n+1)))
  let Y := (Coordinates.ord P (Batch.height (n+1)).ord).trace (v X.slot)
  let b := truth (bitCode d D).formula v

  rw [program,Context.Code.congr,Context.any,cert_ex _ (infinite (n+1))]
  apply iSup_congr
  intro u
  let V' := add v u.val
  let y := (Coordinates.ord P (Batch.height 1).ord).trace u.val
  have t' : Levels t V' := fun i e => s i e
  rw [Context.Code.and,cert_and _ (infinite (n+1)),Context.Bounded.code,
    cert_fromBounded _ (infinite (n+1)),Context.Ref.subset,Template.Boolean.truth_sub]
  refine congrArg₂ (fun x y : Value P => x ⊓ y) ?_ ?_
  · exact congrArg (fun z => u.val ⊆ᴮ z) (s 1 l)
  rw [Context.Code.and,cert_and _ (infinite (n+1))]
  refine congrArg₂ (fun x y : Value P => x ⊓ y) rfl ?_
  apply some_table (v := V') le_rfl le_rfl (t _ le_rfl) _ (s _ le_rfl)
    (fun Z => encodedTables y n Z ⊓ sideTest Z J Y b)
  intro M N
  let V'' := add (add V' M.val) N.val
  have t'' := t'.extend R M.val N.val
  have eq : tableTrace Q V'' = pairCells (n+1) M.val N.val := fresh_table _ _ _ _ _
  rw [Context.Code.and,cert_and _ (infinite (n+1)),← inf_assoc,← eq]
  have left := supply_value cap le_rfl t'' (A.extend R) Q
  have right := sides_value cap t'' Q (j := fun z => j z.1.1) (J := J)
    (w := (w.up id).extend R) (fun p => ((f p).up id u.val).extend R M.val N.val)
    ((X.up id).extend R) (d := fun z => d z.1.1)
    (bitCode (C := (C.bind id).extend R) (fun z => d z.1.1) ((D.up id).extend R))
  exact congrArg₂ (· ⊓ ·) left right



theorem program_iff {t : Batch.Rows n P} (r : t.Decoded) (key : Batch.Arrays.LiteralValues t)
    (cap : CollectsAt (width (n+1)) P) (h : 2 ≤ n+1) (s : Levels c v)
    (f : ∀ p, Computes w v (pointAt P J) p) (X : C.Ref a)
    (D : C.Ref (fun γ => Tower.Syntax.bit (n+1) (d γ)))
    (Y : NodeAt (n+1) → Value P) (b : Value P)
    (g : ∀ k x, Batch.Grove.Exact (t.B 0 (Batch.bottom n (J,k,x))) (lit (row Y b k) x)) (p : P) :
    (SmallName.cert (width (n+1)) v (program h c j w X d D).formula).atCond p ↔
      ∀ k, Same p (row ((Coordinates.ord P (Batch.height (n+1)).ord).trace (v X.slot))
        (truth (bitCode d D).formula v) k) (row Y b k) := by
  rw [program_value cap h s f X D,some_at]
  let A := Coordinates.ord P (Batch.height 1).ord
  let C' : Cards (C.bind id) := fun i l => (c i l).up id
  have s' (u : Obj P) : Levels C' (add v u) := fun i l => s i l
  constructor
  · intro m k
    apply (reads_iff _ _).mp
    apply Value.regular
    intro q l
    obtain ⟨o,e,u,_,h₁,h₂⟩ := m q l
    obtain ⟨a,z,W,H,S⟩ := (some_at ..).mp h₂ o le_rfl
    have hk := (select_iff key rfl cap h (s' u.val) (C.last id) a).mp (Value.down _ z h₁)
    have ew := (recover r (u := A.trace u.val) hk le_rfl W).mp H
    exact ⟨a,z.trans e,(reads_iff _ _).mpr ((sides_exact r ew J _ Y _ b g).mp S k)⟩
  intro m q l
  have small := A.packed_write (infinite (n+1)) ((mk_ord_toType _).le.trans
    (width_bound (by omega))) (packed_point (width_bound (by omega))) t.key
  have sub : (A.write t.key ⊆ᴮ ground P (Batch.height 1).ord) = ⊤ := by
    rw [ground_eq]
    exact A.contained _
  have eq : ∀ k, Same q (A.trace (A.write t.key) k) (t.key k) := by
    rw [A.trace_write]
    exact fun _ _ _ => Iff.rfl
  have e : EqualBoard q (t.Z n) (t.Z n) := fun _ _ _ _ _ => Iff.rfl
  refine ⟨q,le_rfl,⟨_,small⟩,sub.symm ▸ trivial,
    (select_iff key rfl cap h (s' (A.write t.key)) (C.last id) q).mpr eq,
    pick_at (t.Z n) ⟨(recover r eq le_rfl _).mpr e,(sides_exact r e J _ Y _ b g).mpr ?_⟩⟩
  exact fun k s d => m k s (d.trans l)

end Continuum.FiniteHeight.Raised
end
