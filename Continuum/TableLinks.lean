import Continuum.TableSlots

/-! # The first table and the transition to the next table -/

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

open StationaryName

theorem member_iff {g : Γ → Prop} {t : C.Term a} (u : Computes t v x p)
    (B : C.Ref b) (f : C.Bounded g) :
    (cert (base m) v (t.memberIff B f).formula).atCond p ↔
      (reads (truth f.formula v) (lit (x ∈ᴮ v B.slot))).atCond p := by
  simp only [Context.Term.memberIff]
  rw [u.use]
  simp only [Context.Bounded.code,Context.Bounded.iff,Context.Bounded.congr,Context.Bounded.and,
    Context.Bounded.imp,cert_fromBounded _ (Tower.inf m),t_and,truth_imp,truth_rename,
    Context.Ref.inside,Context.known,Context.Ref.keep,t_mem,Language.Matrix.add_none,
    Language.Matrix.add_some]
  rw [reads_iff]
  exact Compiled.agree_at _ _

theorem encodes_value (cap : Collects (base m) P) (h : 1 ≤ m) (c : C.Ref (fun _ => carrier h))
    (A : C.Ref a) {T : Γ → Tab 1} (t : Tables.Named (mono h) C T)
    (hc : v c.slot = ground P (base 1).ord) :
    cert (base m) v (encodes h c A t).formula =
      ⨅ x, ⨅ y, ⨅ s, reads (tableTrace t v x y s)
        (lit ((Tower.Full.points P 1).trace (v A.slot) (triple 1 (x,y,s)))) := by
  let D := Codec.domain (mono h) c
  let l := coord h
  let X := (C.last l).up l
  let Y := (C.bind l).last l
  let W := (C.bind l).bind l
  unfold encodes
  erw [twice cap D _ (mono h) (v := v) hc]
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

theorem step_value (cl : AllPoints P) (cap : Collects (base m) P) (reg : RegularHeight (base i))
    (h : i+1 ≤ m) {c : Cards C} (s : Levels c v) {T : Γ → Tab i} {U : Γ → Tab (i+1)}
    (t : Tables.Named (mono (Nat.le_of_succ_le h)) C T) (u : Tables.Named (mono h) C U) :
    cert (base m) v (Tower.Syntax.step h c t u).formula =
      Tower.Full.link (tableTrace t v) (tableTrace u v) := by
  let D := Codec.domain (mono h) (c _ h)
  let l := coord h
  let X := (C.last l).up l
  let Y := (C.bind l).last l
  let W := (C.bind l).bind l
  let c' := ((c i (Nat.le_of_succ_le h)).up l).up l
  let t' := (t.up l).up l
  let u' := (u.up l).up l
  unfold Tower.Syntax.step Tower.Full.link
  erw [twice cap D _ (mono h) (v := v) (s _ h)]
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
  have r := read_value (C := W) cl cap reg t' c' (fun z => cell i (z.1.2,z.2,b)) _
    (fun z => decide (U z.1.1 z.1.2 z.2 = some b)) (g.congr fun _ => decide_eq_true_iff.symm)
    (v := w) (s i _) (j := cell i (x,y,b)) a
  unfold g at r
  simp only [Tables.Named.cell,Context.Bounded.congr,Context.Ref.link,truth_link] at r
  rw [show Tower.Full.visit (tableTrace t v) (cell i (x,y,b)) =
    Tower.Eval.hit (tableTrace t v) (cell i (x,y,b)) by funext d; exact Tower.Full.visit_eq ..]
  exact r

end Continuum.FiniteHeight.Values
end
