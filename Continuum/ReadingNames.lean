import Continuum.MeetingColumns
import Continuum.DecoderClub

/-! # Soundness and completeness of readings with arbitrary new witnesses -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
open Tower Tower.Syntax Iteration.Final BooleanTest
variable {i n : ℕ} {ρ : Cardinal.{0}}

open Set StationaryName
variable {Z : Tower.Eval.Cells i P} {d : Bool} {b : Table.Address (base i)}

def readingNames (m : ℕ) (b : Table.Address (base i)) (R : Points i → Points i → Value P) :=
  ⨆ f : Candidates (base m) P, enumeration b f.val ⊓
    ⨆ c : Candidates (base m) P, Tower.Full.club ((Tower.Full.points P i).trace c.val) ⊓
      ⨅ x, (pointAt P x ∈ᴮ c.val)ᶜ ⊔ ⨆ y, R x y ⊓
        ⨆ g : Candidates (base m) P, columnGraph b f.val x y g.val

theorem sound_reading (cl : AllPoints P) (reg : RegularHeight (base i))
    (h : (readingNames m b (fun x y => Z x y d)).atCond p) : (Tower.Eval.hit Z b d).atCond p := by
  intro q l
  obtain ⟨r,k,f,ef,u⟩ := (some_at ..).mp h q l
  obtain ⟨t,a,c,hc,ok⟩ := (some_at ..).mp u r le_rfl
  let e := Table.enumeration b
  let Y := (Tower.Full.points P i).trace c.val
  have ac := aligned_club reg (cl _ reg) e (Value.down _ a ef)
    (show ClubAt Y t from (Tower.Full.club_iff _).mp hc)
  refine ⟨t,a.trans k,_,ac,?_⟩
  intro v z x hx
  obtain ⟨mx,st⟩ := (aligned_iff e x).mp hx
  have hit := (imp_at ..).mp ((all_at ..).mp ok x) v z mx
  apply Value.regular
  intro j m'
  obtain ⟨u,t',y,b',i'⟩ := (some_at ..).mp hit j m'
  obtain ⟨n,o,H,hg⟩ := (some_at ..).mp i' u le_rfl
  have nv := o.trans (t'.trans m')
  have nr := nv.trans (z.trans a)
  have stab : stable e f.val n x := fun q l => st q (l.trans nv)
  have eq := column_eq (Value.down _ nr ef) hg stab
  exact ⟨n,o.trans t',eq ▸ Value.down _ o b'⟩

theorem complete_reading (h : base i ≤ base m)
    (a : (Tower.Eval.hit Z b d).atCond p) :
    (readingNames m b (fun x y => Z x y d)).atCond p := by
  let e := Table.enumeration b
  obtain ⟨f,hf⟩ := (Segment.whole h).graph_exists (Columns.target h b) e
  apply pick_at (⟨_,liftV_packed f⟩ : Candidates (base m) P)
  refine ⟨enum_lift hf p,?_⟩
  apply (some_at ..).mpr
  intro q l
  obtain ⟨r,u,c,hc,v⟩ := a q l
  let A := Tower.Full.points P i
  have small : Packed (base m) (A.write c) :=
    A.packed_write (aleph0_le_aleph _) ((mk_ord_toType _).le.trans h) (packed_point h) _
  refine ⟨r,u,⟨_,small⟩,?_,?_⟩
  · rw [Coordinates.trace_write,Tower.Full.club_iff]
    exact hc
  · apply (all_at ..).mpr
    intro x
    apply (imp_at ..).mpr
    intro s k mem
    change (A.trace (A.write c) x).atCond s at mem
    rw [Coordinates.trace_write] at mem
    obtain ⟨G,g⟩ := column_lift hf x s
    exact pick_at (Table.column e x) ⟨v s k x mem,pick_at G g⟩

theorem reading_eq (cl : AllPoints P) (reg : RegularHeight (base i))
    (h : base i ≤ base m) (Z : Tower.Eval.Cells i P) (b : Table.Address (base i)) (d : Bool) :
    readingNames m b (fun x y => Z x y d) = Tower.Eval.hit Z b d :=
  Value.ext fun _ => ⟨sound_reading cl reg,complete_reading h⟩

end Continuum.FiniteHeight.Values
end
