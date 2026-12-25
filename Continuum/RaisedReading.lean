import Continuum.RaisedClub

/-! # The named club reading is equivalent to the internal graph witnesses on the adjusted levels -/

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

def readingNames (m : ℕ) (b : Address (Batch.height i) (Batch.height (i+1)))
    (R : NodeAt i → NodeAt i → Value P) :=
  ⨆ f : Candidates (width m) P, bij (ground P (Batch.height i).ord) (pointAt P b.val) f.val ⊓
    ⨆ c : Candidates (width m) P, club ((Coordinates.ord P (Batch.height i).ord).trace c.val) ⊓
      ⨅ x, (pointAt P x ∈ᴮ c.val)ᶜ ⊔ ⨆ y, R x y ⊓
        ⨆ g : Candidates (width m) P, columnProof b.val f.val x y g.val

theorem sound_reading (h : (readingNames m b' (fun x y => Z x y d)).atCond p) :
    (readValue Z b' d).atCond p := by
  intro q l
  obtain ⟨r,k,f,ef,u⟩ := (some_at ..).mp h q l
  obtain ⟨t,a,c,hc,ok⟩ := (some_at ..).mp u r le_rfl
  let A := whole P (Batch.height i)
  let B := cut P b'.val
  refine ⟨t,a.trans k,matrix A B f.val,_,(bij_iff A B f.val).mp (Value.down _ a ef),
    (club_iff _).mp hc,?_⟩
  intro x v z hx
  have hit := (imp_at ..).mp ((all_at ..).mp ok x) v z hx
  apply (some_at ..).mpr
  intro j l'
  obtain ⟨u,t',y,b,i'⟩ := (some_at ..).mp hit j l'
  obtain ⟨n,o,G,hg⟩ := (some_at ..).mp i' u le_rfl
  have typ := column_sound hg
  exact ⟨n,o.trans t',y,fun r l => ⟨r,le_rfl,typ.down l⟩,Value.down _ o b⟩

theorem fits_whole (l : i ≤ m) : Fits m (whole P (Batch.height i)) :=
  ⟨(mk_ord_toType _).le.trans (width_bound l),packed_point (width_bound l)⟩

theorem fits_cut (s : κ ≤ Order.succ (width m)) (i : Continuum.Index κ) :
    Fits m (cut P i) :=
  ⟨Order.lt_succ_iff.mp ((Continuum.Index.small i).trans_le s),
    fun y => small_index s y.val⟩

theorem complete_reading (l : i ≤ m) (a : (readValue Z b' d).atCond p) :
    (readingNames m b' (fun x y => Z x y d)).atCond p := by
  let A := whole P (Batch.height i)
  let B := cut P b'.val
  have sm : Fits m A := fits_whole l
  apply Value.regular
  intro q k
  obtain ⟨r,u,E,c,hE,hc,v⟩ := a q k
  obtain ⟨f,hf⟩ := sm.write (fits_cut (address_bound l) b'.val) E
  have small : Packed (width m) (A.toCoordinates.write c) :=
    A.toCoordinates.packed_write (infinite m) sm.bound sm.packed c
  refine ⟨r,u,pick_at f ⟨(bij_iff A B _).mpr (hf.symm ▸ hE),
    pick_at (⟨_,small⟩ : Candidates (width m) P) ⟨?_,?_⟩⟩⟩
  · change (club (A.toCoordinates.trace (A.toCoordinates.write c))).atCond r
    rw [Coordinates.trace_write,club_iff]
    exact hc
  apply (all_at ..).mpr
  intro x
  apply (imp_at ..).mpr
  intro s k mem
  change (A.toCoordinates.trace (A.toCoordinates.write c) x).atCond s at mem
  rw [Coordinates.trace_write] at mem
  apply (some_at ..).mpr
  intro t j
  obtain ⟨n,o,y,ty,h⟩ := (some_at ..).mp (v x s k mem) t j
  obtain ⟨w,z,ord⟩ := ty n le_rfl
  rw [← hf] at ord
  have size := (width_bound l).trans (Order.le_succ _)
  obtain ⟨G,g⟩ := column_complete (fits_cut size x) (fits_cut size y) ord
  exact ⟨w,z.trans o,y,Value.down _ z h,pick_at G g⟩

theorem reading_eq (l : i ≤ m) (Z : Board (Batch.height i) P)
    (b : Address (Batch.height i) (Batch.height (i+1))) (d : Bool) :
    readingNames m b (fun x y => Z x y d) = readValue Z b d :=
  Value.ext fun _ => ⟨sound_reading,complete_reading l⟩

end Continuum.FiniteHeight.Raised
end
