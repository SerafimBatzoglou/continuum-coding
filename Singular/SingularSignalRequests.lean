import SingularSignalCoverage
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Sentence
open Continuum Cardinal Language
variable {α : Type} {W : Type 1}
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open SmallName Internal Value
open Diagram (Token limit book)
open Stage (Listed see)
open Literal (big enough cells levels)
open FiniteHeight.Template.Boolean (truth_sub list_truth)
open SmallName.Compiled (t_mem t_eq t_and t_neg)
open Ladder (lvl)
open Continuum.Index (rank rank_lt ofOrd rank_ofOrd)
open Iteration.Final (Same)
variable {P : Type} [Preorder P] [Nonempty P] {p r : P} {q : Quiz → Obj P}
  {ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁} {A : Listed K limit (book ch) P}

variable {b x y w : Obj P} {i : Token}
open StationaryName (Name)

theorem coversAll {f : Existential Input} {B : Token → Name K P}
    (cap : Collects K P) (e : RightAt q p) (t : ∀ r ≤ p, DenseCheck f B q r)
    (u : Packed K b) (h : (ordinalValue b).atCond p) :
    ∃ r ≤ p, ∃ x w : Candidates K P, (checked f q b x.val w.val).atCond r := by
  obtain ⟨r,l,i,g⟩ := findOrdinal cap u h
  obtain ⟨y,a,c⟩ := represent (B i)
  have sub := subset_shift (x := y.val) (eq_flip (e.down l).2.2) (c r)
  obtain ⟨s,d,w⟩ := t r l i b y.val g sub (cellAgreement r a)
  exact ⟨s,d.trans l,y,w⟩

theorem hitDense (A : Listed K limit (book ch) P) (z : Exact (see A)) (e : RightAt q p)
    (c : Candidates K P) : ∃ r ≤ p, ∃ b w : Candidates K P, (hit core q b.val w.val).atCond r := by
  obtain ⟨r,l,m|m⟩ := casesAt (q (.inl .x) ⊆ᴮ q (.inl .k)) p
  · obtain ⟨t,d,b,w,h⟩ := covered A.onto (denseCheck A z (e.down l)) m
    exact ⟨t,d.trans l,b,w,Literal.right_at h⟩
  exact ⟨r,l,c,c,Literal.left_at m⟩

theorem fullDense (A : Listed K limit (book ch) P) (z : Exact (see A)) (e : RightAt q p)
    (u : Packed K (q (.inl .b))) (c : Candidates K P) :
    ∃ r ≤ p, ∃ x w : Candidates K P, (full core q x.val w.val).atCond r := by
  obtain ⟨r,l,m|m⟩ := casesAt (ordinalValue (q (.inl .b))) p
  · have g (t : P) (d : t ≤ r) := denseCheck A z (e.down (d.trans l))
    obtain ⟨t,d,b,w,h⟩ := coversAll (A.cap.mono enough) (e.down l) g u m
    exact ⟨t,d.trans l,b,w,Literal.right_at h⟩
  exact ⟨r,l,c,c,Literal.left_at m⟩

end Singular.Signal.Sentence
end
