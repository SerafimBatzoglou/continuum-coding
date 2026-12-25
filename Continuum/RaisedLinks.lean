import Continuum.RaisedCells

/-! # The first table and each subsequent table link in the membership syntax -/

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
open Tower Tower.Syntax Iteration.Final BooleanTest
variable {i n : ℕ} {ρ : Cardinal.{0}}


open Set StationaryName
open Values (at_all at_ex guard_sup guard_inf)
variable {κ μ : Cardinal.{0}}

open Batch (Board Address readValue)
variable {Z : Board (Batch.height i) P} {d : Bool} {b' : Address (Batch.height i) (Batch.height (i+1))}

def nextTable (Y : Board (Batch.height i) P) (Z : Board (Batch.height (i+1)) P) :=
  ⨅ u, ⨅ v, ⨅ s, reads (Z u v s) (readValue Y (Batch.cell i (u,v,s)))

theorem member_iff {g : Γ → Prop} {t : C.Term a} (u : Computes t v x p)
    (B : C.Ref b) (f : C.Bounded g) :
    (cert (width m) v (t.memberIff B f).formula).atCond p ↔
      (reads (truth f.formula v) (lit (x ∈ᴮ v B.slot))).atCond p := by
  simp only [Context.Term.memberIff]
  rw [u.use]
  simp only [Context.Bounded.code,Context.Bounded.iff,Context.Bounded.congr,Context.Bounded.and,
    Context.Bounded.imp,cert_fromBounded _ (infinite m),t_and,truth_imp,truth_rename,
    Context.Ref.inside,Context.known,Context.Ref.keep,t_mem,Language.Matrix.add_none,
    Language.Matrix.add_some]
  rw [reads_iff]
  exact Compiled.agree_at _ _

theorem encodes_value (cap : CollectsAt (width m) P) (h : 1 ≤ m) (c : C.Ref (fun _ => carrier h))
    (A : C.Ref a) {T : Γ → Tab 1} (t : Tables.Named (mono h) C T)
    (hc : v c.slot = ground P (Batch.height 1).ord) :
    cert (width m) v (encodes h c A t).formula =
      ⨅ x, ⨅ y, ⨅ s, reads (tableTrace t v x y s)
        (lit ((Coordinates.ord P (Batch.height 1).ord).trace (v A.slot) (Batch.triple 0 (x,y,s)))) := by
  let D := Codec.domain (mono h) c
  let l := coord h
  let X := (C.last l).up l
  let Y := (C.bind l).last l
  let W := (C.bind l).bind l
  unfold encodes
  erw [twice cap D _ (width_bound h) (v := v) hc]
  apply iInf_congr
  intro x
  apply iInf_congr
  intro y
  let w := add (add v (pointAt P x)) (pointAt P y)
  erw [bool_all (C := W) (v := w)]
  apply iInf_congr
  intro s
  apply Value.ext
  intro p
  have U := at_point (C := W) (v := w) h (fun z => z.1.2) X (j := x) rfl p
  have V := at_point (C := W) (v := w) h Prod.snd Y (j := y) rfl p
  have a := triple_value (C := W) (x := fun z => z.1.2) (y := Prod.snd) (h.trans (Nat.le_succ _)) U V s
  let g := ((t.up l).up l).cell s (x := fun z => z.1.2) (y := Prod.snd) X Y
  have r := member_iff a ((A.up l).up l) g
  unfold g at r
  simp only [Tables.Named.cell,Context.Bounded.congr,Context.Ref.link,truth_link] at r
  exact r

theorem step_value (cap : CollectsAt (width m) P)
    (h : i+1 ≤ m) {c : Cards C} (s : Levels c v) {T : Γ → Tab i} {U : Γ → Tab (i+1)}
    (t : Tables.Named (mono (Nat.le_of_succ_le h)) C T) (u : Tables.Named (mono h) C U) :
    cert (width m) v (Tower.Syntax.step h c t u).formula =
      nextTable (tableTrace t v) (tableTrace u v) := by
  let D := Codec.domain (mono h) (c _ h)
  let l := coord h
  let X := (C.last l).up l
  let Y := (C.bind l).last l
  let W := (C.bind l).bind l
  let c' := ((c i (Nat.le_of_succ_le h)).up l).up l
  let t' := (t.up l).up l
  let u' := (u.up l).up l
  unfold Tower.Syntax.step nextTable
  erw [twice cap D _ (width_bound h) (v := v) (s _ h)]
  apply iInf_congr
  intro x
  apply iInf_congr
  intro y
  let w := add (add v (pointAt P x)) (pointAt P y)
  erw [bool_all (C := W) (v := w)]
  apply iInf_congr
  intro b
  have a (p : P) := cell_value (C := W) h c' (x := fun z => z.1.2) (y := Prod.snd) (s i _)
    (at_point (C := W) (v := w) h (fun z => z.1.2) X (j := x) rfl p)
    (at_point (C := W) (v := w) h Prod.snd Y (j := y) rfl p) b
  let g := u'.cell b (x := fun z => z.1.2) (y := Prod.snd) X Y
  have r := read_value (C := W) (Nat.le_of_succ_le h) cap t' c' (fun z => cell i (z.1.2,z.2,b)) _
    (fun z => decide (U z.1.1 z.1.2 z.2 = some b)) (g.congr fun _ => decide_eq_true_iff.symm)
    (v := w) (s i _) (j := Batch.cell i (x,y,b)) a
  unfold g at r
  simp only [Tables.Named.cell,Context.Bounded.congr,Context.Ref.link,truth_link] at r
  exact r

end Continuum.FiniteHeight.Raised
end
