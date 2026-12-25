import Continuum.AdjustedColumns

/-! # Finite decisions for the source graph at the adjusted size -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Adjusted.Compiled
open Cardinal Value Language bSet SmallName SmallName.Internal
open Language.Matrix (add)
open Preparation.Batch (width height infinite height_le)
open Preparation.Batch.Arrays (Domain edgesAt)
open SmallName.Compiled (t_mem t_eq t_neg t_and nat_eq slot_eq slot_mem const_neg const_and
  liftH liftH_mem liftH_ord ground_matrix base pres data testRow present omitAt shape c d)
open BooleanTest.Game (pick_at left_at right_at)
open Game

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α β : Type} {p : P}
open SmallName.Compiled (Settled Reads)
open Hereditary
variable {Γ : Type 1} {C : Context Γ}
    {a b d : Γ → H} {v : C.Slot → Obj P} {q : P} {x y : Obj P}
open BooleanTest Language.Source BooleanTest.Presented
variable {s : Γ → H} {i j k : Γ → ℕ} {n m l : ℕ}
    {T : C.Ref s} {o : C.Ref (fun _ => O)}
    {X : C.Term (fun γ => nat (i γ))} {Y : C.Term (fun γ => nat (j γ))}
    {Z : C.Term (fun γ => nat (k γ))}

def TestsAt (v : α → Obj P) (p : P) (f : Existential α) (A : Prop) :=
  Settled p (val v f) A

namespace TestsAt
variable {f g : Existential α} {w : α → Obj P} {A B : Prop}

theorem and (a : TestsAt w p f A) (b : TestsAt w p g B) :
    TestsAt w p (f.and g) (A ∧ B) := by
  unfold TestsAt val at *
  rw [cert_and _ (infinite 2)]
  exact fun q l => and_congr (a q l) (b q l)

theorem or (a : TestsAt w p f A) (b : TestsAt w p g B) :
    TestsAt w p (f.or g) (A ∨ B) := by
  unfold TestsAt val at *
  rw [cert_or]
  exact Settled.sup a b

theorem congr (h : TestsAt w p f A) (e : A ↔ B) : TestsAt w p f B :=
  Settled.congr h e

theorem by_cases (h : SmallName.dense p (fun q => TestsAt w q f A)) :
    TestsAt w p f A := Settled.dense h

theorem some_nat {b : α} {f : Existential (Option α)} {R : ℕ → Prop}
    (o : w b = ground P Ordinal.omega0)
    (h : ∀ n : ℕ, TestsAt (add w (ground P n)) p f (R n)) :
    TestsAt w p (.ex ((Existential.fromBounded (.mem none (some b))).and f)) (∃ n, R n) := by
  unfold TestsAt val at *
  rw [someOf (naturals P) _ _ _ o]
  exact Settled.some_val h
end TestsAt

theorem Computes.eq_test (h : Computes X v (ground P n) p) (g : Computes Y v (ground P m) p) :
    TestsAt v p (X.natEq Y).yes.formula (n = m) :=
  fun _ d => ((h.down d).natEq (g.down d)).1

theorem Computes.ne_test (h : Computes X v (ground P n) p) (g : Computes Y v (ground P m) p) :
    TestsAt v p (X.natEq Y).no.formula (n ≠ m) := by
  intro q d
  rw [((h.down d).natEq (g.down d)).2,const_neg]
  rfl

theorem Computes.lt_test (h : Computes X v (ground P n) p) (g : Computes Y v (ground P m) p) :
    TestsAt v p (X.natLt Y).yes.formula (n < m) :=
  fun _ d => ((h.down d).natLt (g.down d)).1

theorem Computes.place (h : Computes X v (ground P n) p) (g : Computes Y v (ground P m) p)
    (o : C.Ref (fun _ => O)) (ho : v o.slot = ground P Ordinal.omega0) :
    Computes (Source.place o X Y) v (ground P (label n m)) p :=
  (h.pairNat g o ho).plus (numeral_value _ 2 p)

theorem choose_bit {g : Γ → Prop} [DecidablePred g] {B : C.Both g} {bit : Value P}
    (h : Dual B v bit) {b : Bool} (e : (lit bit b).atCond p) :
    Computes (B.cases (Context.Term.numeral C 1) (Context.Term.numeral C 0)) v
      (ground P b.toNat) p := by
  refine ⟨small_nat _ _,fun z q l => ?_⟩
  unfold Dual val at h
  simp only [val,Context.Both.cases,Context.Code.congr,Context.Code.or,Context.Code.and,
    Context.Code.up,cert_or,cert_and _ (infinite 2),cert_rename,
    show add v z.val ∘ some = v from rfl,h.1,h.2]
  have one := (numeral_value v 1 p).graph z
  have zero := (numeral_value v 0 p).graph z
  cases b
  · change bit.no.atCond p at e
    constructor
    · intro g
      apply Value.regular
      intro r d
      obtain ⟨s,k,u|u⟩ := g r d
      · exact False.elim (e s (k.trans (d.trans l)) u.1)
      · exact ⟨s,k,(zero s (k.trans (d.trans l))).mp u.2⟩
    · exact fun m => right_at ⟨Value.down _ l e,(zero q l).mpr m⟩
  · change bit.atCond p at e
    constructor
    · intro g
      apply Value.regular
      intro r d
      obtain ⟨s,k,u|u⟩ := g r d
      · exact ⟨s,k,(one s (k.trans (d.trans l))).mp u.2⟩
      · exact False.elim (u.1 s le_rfl (Value.down _ (k.trans (d.trans l)) e))
    · exact fun m => left_at ⟨Value.down _ l e,(one q l).mpr m⟩

theorem length_value (T : C.Ref s) (I : C.Ref (fun γ => nat (i γ)))
    (hi : v I.slot = ground P n) {b : Bool} (e : (lit (word (v T.slot) n) b).atCond p) :
    Computes (Source.lengthCode T i I) v (ground P (5+2*n+b.toNat : ℕ)) p := by
  let bit := (I.inside T).both.congr (q := fun γ => Pattern.seq (s γ) (i γ) = true)
    fun _ => (Pattern.seq_iff _ _).symm
  have h : Dual bit v (word (v T.slot) n) := by
    have h := Dual.of_signs (bounded_signs (I.inside T) v)
    simp only [Context.Ref.inside,t_mem,hi] at h
    exact h
  have ix : Computes I.term v (ground P n) p := hi ▸ ref_value I (v := v) (hi.symm ▸ small_nat P n) p
  unfold Source.lengthCode
  apply Computes.plus
  · exact (numeral_value v 5 p).plus ((numeral_value v 2 p).times ix)
  · apply Computes.congr
    exact choose_bit h e
end Continuum.Adjusted.Compiled
end
