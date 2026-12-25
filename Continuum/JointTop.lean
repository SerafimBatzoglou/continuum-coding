import Continuum.NamedBranches
import Continuum.RowPreservation

/-! # The two top orders and the top certificate on one forcing -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points)
variable {i m : ℕ} {θ : Cardinal.{0}} {P R I : Type} [Preorder P] [Preorder R]
    {A : Arithmetic θ (base i)} {Z : I → Stem (base i) → Value P}
    {p : P} {x y : Points i} {N : Stem (base i) → Value P}

open FiniteHeight (mono succ)
open FiniteHeight.Tower (regular inf)

abbrev TopOrder (m : ℕ) (A : Arithmetic (base m) (base (m+1))) :=
  Table.Step (upperName A (J.tree (I := FiniteHeight.Index (m+1)) A))

theorem top_orders (rules : Fact3) (h : Lower (m+1+1)) :
    let A := arithmetic m (fun j l => h j (Nat.lt_succ_of_lt l))
    ∃ Z : Stems (m+1) (m+1) (TopOrder m A), ∃ X : Cells (m+1) (TopOrder m A),
      #(TopOrder m A) ≤ base (m+1+1) ∧ BeforeSelection (m+1) (m+1) (TopOrder m A) ∧
      Safe (m+1) (m+1) (TopOrder m A) ∧ TreesAt A Z ∧
      Table.Decodes X (upperName A Z) ∧
      ∀ (S : Type) [Preorder S] (π : Projection S (TopOrder m A)),
        StationaryName.ClosurePoints (base (m+1)) S → ∀ j,
          cert (pullCells π X) 0 (m+1) rfl j =
            pathValue (relation A (pullTrees π Z j)) := by
  have low : Lower (m+1) := fun j l => h j (Nat.lt_succ_of_lt l)
  have top := h (m+1) (Nat.lt_succ_self _)
  let A := arithmetic m low
  let I := FiniteHeight.Index (m+1)
  let N := J.tree (I := I) A
  let d := upperName A N
  let π := Table.Step.prior d
  let Z := pullTrees π N
  let X := Table.Step.written d
  have cl : ShortClosed (base (m+1)) (TopOrder m A) :=
    Table.Step.closed (regular m) J.closed
  have kn : PairKnaster (base (m+1+1)) (TopOrder m A) := by
    rw [← succ (m+1)]
    exact Projection.OverKnaster.total (π := π) (over_table d A) J.knaster
  have sz : #(TopOrder m A) ≤ base (m+1+1) :=
    Table.Step.size (regular m) le_rfl (succ _) (large_power top)
      (trees A le_rfl (succ _) (large_power top) (mk_ord_toType _).le)
  have keep := keeps le_rfl (regular m) low top cl (cc_of_knaster (inf _) kn)
    (DenseSize.of_size sz)
  have t : TreesAt A Z := table_after (trees_forced A I) d J.closed
  have v : Table.Decodes X (upperName A Z) := by
    rw [show Z = pullTrees π N from rfl,upper_lift]
    exact Table.Step.decodes (regular m) d
  refine ⟨Z,X,sz,⟨keep,kn⟩,keep.safe rules,t,v,?_⟩
  intro S _ σ reg j
  apply top_certificate (fun j => (t.displayed j).lift σ) _ (regular m) reg
  change Table.Decodes (pullCells σ X) (upperName A (pullTrees σ Z))
  rw [upper_lift]
  exact v.lift σ

end Continuum.Preparation
end
