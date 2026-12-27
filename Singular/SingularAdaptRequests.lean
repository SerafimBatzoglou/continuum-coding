import SingularAdaptCoverage
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt.Apply
open Continuum Cardinal Language
variable {α : Type} {W : Type 1}
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open SmallName Internal Value
open Check (big cells)
open Sentence (Input Quiz Out args call core task compile sigma Prepared read call_comp checked
  read_value unique hit full value subset_shift)
open FiniteHeight.Template.Boolean (truth_sub list_truth)
open SmallName.Compiled (t_mem t_eq t_and t_neg)
open Continuum.Index (rank rank_lt ofOrd rank_ofOrd)
open Iteration.Final (Same)
variable {P : Type} [Preorder P] [Nonempty P] {p r : P} {q : Quiz → Obj P}
  {A : Built top book P}

variable {b x y w : Obj P} {i : Token}
open StationaryName (Name)

theorem coversAll {f : Existential Input} {B : Token → Name top P}
    (cap : Bounds top P) (e : RightAt q p) (t : ∀ r ≤ p, DenseCheck f B q r)
    (u : Packed top b) (h : (ordinalValue b).atCond p) :
    ∃ r ≤ p, ∃ x w : Candidates top P, (checked f q b x.val w.val).atCond r := by
  obtain ⟨r,l,i,g⟩ := findOrdinal cap u h
  obtain ⟨y,a,c⟩ := represent (B i)
  have sub := subset_shift (x := y.val) (eq_flip (e.down l).2.2) (c r)
  obtain ⟨s,d,w⟩ := t r l i b y.val g sub (cellAgreement r a)
  exact ⟨s,d.trans l,y,w⟩

theorem hitDense (A : Built top book P) (z : Exact (see A)) (e : RightAt q p)
    (c : Candidates top P) : ∃ r ≤ p, ∃ b w : Candidates top P, (hit core q b.val w.val).atCond r := by
  obtain ⟨r,l,m|m⟩ := casesAt (q (.inl .x) ⊆ᴮ q (.inl .k)) p
  · obtain ⟨t,d,b,w,h⟩ := covered A z (e.down l) m
    exact ⟨t,d.trans l,b,w,Literal.right_at h⟩
  exact ⟨r,l,c,c,Literal.left_at m⟩

theorem fullDense (A : Built top book P) (z : Exact (see A)) (e : RightAt q p)
    (u : Packed top (q (.inl .b))) (c : Candidates top P) :
    ∃ r ≤ p, ∃ x w : Candidates top P, (full core q x.val w.val).atCond r := by
  obtain ⟨r,l,m|m⟩ := casesAt (ordinalValue (q (.inl .b))) p
  · have g (t : P) (d : t ≤ r) := denseCheck A z (e.down (d.trans l))
    obtain ⟨t,d,b,w,h⟩ := coversAll A.bounds (e.down l) g u m
    exact ⟨t,d.trans l,b,w,Literal.right_at h⟩
  exact ⟨r,l,c,c,Literal.left_at m⟩

end Singular.Signal.Adapt.Apply
end
