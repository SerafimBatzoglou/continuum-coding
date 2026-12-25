import Continuum.HeightFactors

/-! # A finite tower of table and tree names in one forcing -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points)
variable {i m : ℕ} {θ : Cardinal.{0}} {P R I S : Type} [Preorder P] [Preorder R] [Preorder S]
    {A : Arithmetic θ (base i)} {Z : I → Stem (base i) → Value P}
    {p : P} {N : Stem (base i) → Value P} {π : Projection R P} {C : I → Value R}

open StationaryName
open FiniteHeight (mono strict succ)
open FiniteHeight.Tower (inf regular)
variable {H : Arithmetic (base i) (base (i+1))}
    {U : Stems m (i+1) P} {X : Cells (i+1) P} {W : Cells m P}

inductive Built (P : Type) [Preorder P] :
    ∀ {m i : ℕ}, Cells m P → Arithmetic (base i) (base (i+1)) →
      Cells (i+1) P → Stems m (i+1) P → Prop where
  | top {i : ℕ} {H : Arithmetic (base i) (base (i+1))}
      {U : Stems (i+1) (i+1) P} {X : Cells (i+1) P}
      (trees : ∀ j, Displayed H (U j))
      (table : Table.Decodes X (upperName H U)) : Built P X H X U
  | next {i m : ℕ} {H : Arithmetic (base i) (base (i+1))}
      {G : Arithmetic (base (i+1)) (base (i+2))}
      {U : Stems m (i+1) P} {X : Cells (i+1) P} {W : Cells m P}
      {V : Stems m (i+2) P} {Y : Cells (i+2) P}
      (l : i+2 ≤ m) (tail : Built P W G Y V)
      (trees : ∀ j, Displayed H (U j))
      (table : Table.Decodes X (lowerName Y))
      (sides : ∀ j, pathValue (relation G (V j)) = selection (Nat.le_of_succ_le l) H U j) :
      Built P W H X U

namespace Built

theorem displayed (b : Built P W H X U) (j) : Displayed H (U j) := by
  cases b with
  | top t _ => exact t j
  | next _ _ t _ _ => exact t j

theorem functional (b : Built P W H X U) (p : P) : Functional X p := by
  cases b with
  | top _ d => exact d.1 p
  | next _ _ _ d _ => exact d.1 p

theorem lift (b : Built P W H X U) (π : Projection R P) (points : AllPoints P)
    (reg : RegularHeight θ) (cl : ShortClosed θ P) (cc : π.QuotientCC θ)
    (le : θ ≤ base (i+1)) :
    Built R (pullCells π W) H (pullCells π X) (pullTrees π U) := by
  induction b with
  | @top i H U X t d =>
    refine top (fun j => (t j).lift π) ?_
    rw [upper_lift]
    exact d.lift π
  | @next i m H G U X W V Y l b t d s ih =>
    have lt := le.trans_lt G.lt
    refine next l (ih lt.le) (fun j => (t j).lift π) ?_ ?_
    · rw [lower_lift]
      exact d.lift π
    · intro j
      simp only [selection_lift,← s]
      exact BranchLift.stable π reg cl lt (points _ G.high) cc G (V j)

theorem certificate (b : Built P W H X U) (points : AllPoints P)
    {t : ℕ} (e : (i+1)+t = m) (j) :
    cert W t (i+1) e j = pathValue (relation H (U j)) := by
  induction b generalizing t with
  | @top i H U X a d =>
    obtain rfl : t = 0 := by omega
    exact top_certificate a d H.high (points _ H.high) j
  | @next i m H G U X W V Y l b a d s ih =>
    cases t with
    | zero => omega
    | succ t => exact descend_cert e a (fun k => (ih (by omega) k).trans (s k)) j

end Built

end Continuum.Preparation
end
