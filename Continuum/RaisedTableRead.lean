import Continuum.RaisedReading
import Continuum.ReadingSlots

/-! # Evaluating the table formula on the actual initial segment of each address -/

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

theorem some_of {X : Type} {e : X → V m} (D : C.Domain e) {g : Γ × X → Prop}
    (f : (C.bind e).Code g) (h : ρ ≤ width m)
    (u : v D.ref.slot = ground P ρ.ord) :
    cert (width m) v (D.someOf f).formula =
      ⨆ j : Continuum.Index ρ, cert (width m) (add v (pointAt P j)) f.formula := by
  have sz : Packed (width m) (v D.ref.slot) := by
    rw [u]
    exact Packed.ground_packed (infinite m) _ ((card_ord _).le.trans h)
  exact cert_someOf _ (infinite m) _ _ _ (u.trans (ground_eq ..)) sz

def linkValue (i : ℕ) (R : Obj P) (x y : NodeAt i) :=
  bSet.pair (pointAt P x) (pointAt P y) ∈ᴮ R

theorem reading_value (hi : i ≤ m) (cap : CollectsAt (width m) P) (h : base i ≤ base m)
    (c : C.Ref (fun _ => Codec.carrier h)) (J : C.Ref a) (R : C.Ref b)
    (hc : v c.slot = ground P (Batch.height i).ord) {u : Address (Batch.height i) (Batch.height (i+1))}
    (hj : v J.slot = pointAt P u.val) :
    cert (width m) v (Columns.reading h c J R).formula =
      readingNames m u (linkValue i (v R.slot)) := by
  let l := (Codec.ordinal h).val
  let D := Codec.domain h c
  let s := C.bind (id : V m → V m)
  let d := (D.up id).up id
  have inf := infinite m
  simp only [Columns.reading,Context.any,Context.Code.and,Context.Bounded.code,
    Codec.someClub,Codec.someSet,Context.cover,Context.Code.congr,
    cert_and _ inf,cert_ex _ inf,cert_fromBounded _ inf,readingNames]
  apply iSup_congr
  intro F
  refine congrArg₂ (· ⊓ ·) ?_ ?_
  · have e := Values.bij_value (c.up id) (J.up id) (C.last id) (add v F.val)
    simpa only [Context.last,Context.Ref.up,Language.Matrix.add_none,
      Language.Matrix.add_some,hc,hj] using e
  apply iSup_congr
  intro S
  erw [club_eval h d (s.last id) (v := add (add v F.val) S.val) hc]
  congr 1
  erw [each cap d _ (width_bound hi) (v := add (add v F.val) S.val) hc]
  apply iInf_congr
  intro x
  rw [Context.Code.or,cert_or]
  congr 1
  · simp only [cert_fromBounded _ inf,Context.Bounded.neg,t_neg,
      Context.Ref.inside,t_mem,Context.last,Context.Ref.up,Language.Matrix.add_none,
      Language.Matrix.add_some]
  erw [some_of (d.up l) _ (width_bound hi) (v := add (add (add v F.val) S.val) (pointAt P x)) hc]
  apply iSup_congr
  intro y
  simp only [cert_and _ inf,cert_fromBounded _ inf,cert_ex _ inf,Context.Ref.link,truth_link]
  congr 1
  apply iSup_congr
  intro G
  let M := s.bind (id : V m → V m)
  let w := add (add (add (add (add v F.val) S.val) (pointAt P x)) (pointAt P y)) G.val
  have a := Values.column_value (((((C.last id).up id).up l).up l).up id)
    (((((J.up id).up id).up l).up l).up id) (((M.last l).up l).up id)
    (((M.bind l).last l).up id) (((M.bind l).bind l).last id) w
  simpa only [w,Context.Ref.up,Context.last,Language.Matrix.add_none,Language.Matrix.add_some,
    hj,columnProof] using a

def tableTrace {h : base i ≤ base m} {T : Γ → Tab i} (t : Tables.Named h C T)
    (v : C.Slot → Obj P) : Board (Batch.height i) P :=
  fun x y d => linkValue i (v (t.ref d).slot) x y

theorem read_value (l : i ≤ m) (cap : CollectsAt (width m) P)
    {h : base i ≤ base m} {T : Γ → Tab i} (t : Tables.Named h C T)
    (c : C.Ref (fun _ => Codec.carrier h)) (u : Γ → Table.Address (base i))
    (addr : C.Term (fun γ => (Columns.target h (u γ)).bound))
    (f : Γ → Bool) (B : C.Bounded (fun γ => f γ = true))
    (hc : v c.slot = ground P (Batch.height i).ord) {j : Address (Batch.height i) (Batch.height (i+1))}
    (z : ∀ p, Computes addr v (pointAt P j.val) p) :
    cert (width m) v (Tower.Syntax.read t c u addr f B).formula =
      reads (truth B.formula v) (readValue (tableTrace t v) j) := by
  let a := fun γ => (Columns.target h (u γ)).bound
  unfold Tower.Syntax.read
  erw [by_bit (C := C) (v := v)]
  apply congrArg (reads _)
  funext d
  apply Value.ext
  intro p
  rw [(z p).use,← reading_eq l (tableTrace t v) j d]
  simp only [Columns.tableRead,Context.Code.congr]
  have r := reading_value l (v := add v (pointAt P j.val)) cap h (c.keep a)
    (C.known a) ((t.ref d).keep a) hc (u := j) rfl
  rw [r]
  rfl
end Continuum.FiniteHeight.Raised
end
