import SingularSignalValue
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

attribute [local irreducible] core

theorem single (A : Listed K limit (book ch) P) (z : Exact (see A))
    (e : RightAt q p) {v : Obj P} (u : Packed K b) (t : Packed K w) (d : Packed K v)
    (m : (checked core q b x w).atCond p) (n : (checked core q b y v).atCond p) :
    (x =ᴮ y).atCond p := by
  apply Value.regular
  intro r l
  obtain ⟨a,h,i,g⟩ := findOrdinal (A.cap.mono enough) u (Value.down (ordinalValue b) l m.1)
  have j := e.down (h.trans l)
  have s := Value.down (checked core q b x w) (h.trans l) m
  have f := Value.down (checked core q b y v) (h.trans l) n
  have b₁ := check_sound (x := x) (w := w) A z j g s t
  have b₂ := check_sound (x := y) (w := v) A z j g f d
  exact ⟨a,h,by_cells (x := x) (y := y) (subset_shift (x := x) j.2.2 s.2.1) (subset_shift (x := y) j.2.2 f.2.1)
    (fun k u l => (b₁ k u l).trans (b₂ k u l).symm)⟩


end Singular.Signal.Sentence
end
