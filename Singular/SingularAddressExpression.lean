import SingularDiagramResult
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Address
open Continuum Cardinal Value Set SmallName Internal Language
open FiniteHeight (base Points Context mono)
open FiniteHeight.Tower FiniteHeight.Tower.Syntax FiniteHeight.Values
open Continuum.Index (rank)
local notation "Ix" => Continuum.Index
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {g : α → Obj P}
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

/-- Slots supply all variables. Truth at every interpretation is proved
below directly by evaluation on names. -/
abbrev box (α : Type) : Context 2 PEmpty.{2} := ⟨α,fun z => z.elim⟩

def variableAt (a : α) {v : PEmpty.{2} → FiniteHeight.V 2} : (box α).Ref v :=
  ⟨a,fun z => z.elim⟩

structure Expr (α : Type) where
  pts : PEmpty.{2} → Points 1
  term : (box α).Term (fun z => coord (show 1 ≤ 2 by decide) (pts z))

def atom (a : α) : Expr α := ⟨fun z => z.elim,(variableAt a).term⟩

def pair (x y : Expr α) : Expr α :=
  let l : 1 ≤ 2 + 1 := by decide
  let t := FiniteHeight.Tuple.Built.one (mono l) (inf 1) y.pts y.term
  let z := t.cons x.pts x.term
  ⟨_,z.rank⟩

def triple (x y : Expr α) (b : Bool) : Expr α :=
  ⟨_,tripleCode (show 1 ≤ 2+1 by decide) x.pts y.pts x.term y.term b⟩

def sign (x : Expr α) (b : Bool) : Expr α :=
  ⟨_,tagCode (show 1 ≤ 2 by decide) x.pts x.term b⟩

def Has (g : α → Obj P) (t : Expr α) (i : Points 1) :=
  ∀ p, Computes t.term g (pointAt P i) p

variable {u v : Expr α} {x y : Points 1}

theorem variable_has {a : α} (e : g a = pointAt P x) : Has g (atom a) x := by
  have z : Packed (base 2) (g a) := by
    rw [e,at_rank]
    exact Packed.ground_packed (aleph0_le_aleph _) _ (FiniteHeight.Tuple.sizeOfRank
      (mono (show 1 ≤ 2+1 by decide)) x)
  intro p
  rw [← e]
  exact ref_value (variableAt a) z p

def twice (x y : Points 1) : Points 1 :=
  let B := Packing.coord (inf 1)
  (B.pair B).rank (x,y)

theorem Has.pair (a : Has g u x) (b : Has g v y) : Has g (pair u v) (twice x y) := by
  intro p
  let l : 1 ≤ 2+1 := by decide
  exact ((single (C := box α) (g := v.pts) (mono l) (inf 1) (b p)).cons (g := u.pts) (a p)).rank

theorem Has.triple (a : Has g u x) (b : Has g v y) (j : Bool) :
    Has g (triple u v j) (FiniteHeight.Tower.triple 1 (x,y,j)) :=
  fun p => triple_value (C := box α) (show 1 ≤ 2+1 by decide) (x := u.pts) (y := v.pts)
    (a p) (b p) j

theorem Has.sign (a : Has g u x) (j : Bool) : Has g (sign u j) (tag (x,j)) :=
  fun p => tag_value (C := box α) (show 1 ≤ 2 by decide) (x := u.pts) (a p) j

end Singular.Signal.Address
end
