import OmegaAD.VectorSyntax

/-! Completion of the literal tree predicate. -/
noncomputable section
namespace OmegaAD.Logic
open Continuum Value Tree
variable {Γ : Type} {C : Context Γ} {n : ℕ} {v : Γ → Vec I n}

def highT (C : Context Γ) (n : ℕ) : Test arithmetic C (fun w _ => high n w.Y) := by
  unfold high
  apply Test.all
  apply Test.ex
  apply Test.exNums
  let i := (Term.last arithmetic C).up.vup n
  let a := (Term.last arithmetic C.addVar).vup n
  let x := Numbers.last C.addVar.addVar n
  exact (i.lt a).and (x.mem a)

namespace Tuple
def pairT (i : Tuple C v) (pol : Bool) :
    Test arithmetic C (fun w z => Tree.pair
      (level (Tree.read (Forcing.fromRows w.A)) (v z)) w.Y pol) := by
  unfold Tree.pair
  apply Test.ex
  apply Test.exNums
  apply Test.ex
  apply Test.exNums
  let j := ((i.up.vup n).up.vup n)
  let a := (((Term.last arithmetic C).vup n).up.vup n)
  let x := ((Numbers.last C.addVar n).up.vup n)
  let b := (Term.last arithmetic (C.addVar.nums n)).vup n
  let y := Numbers.last (C.addVar.nums n).addVar n
  apply Test.and
  · exact (a.lt b).and ((x.mem a).and (y.mem b))
  · cases pol
    · exact (j.levelT a x b y).neg
    · exact j.levelT a x b y

def susT (i : Tuple C v) :
    Test arithmetic C (fun w z => susTest
      (level (Tree.read (Forcing.fromRows w.A)) (v z)) w.Y) :=
  (highT C n).imp ((i.pairT true).and (i.pairT false))

def specialT (i : Tuple C v) :
    Test arithmetic C (fun w z => special (level (Tree.read (Forcing.fromRows w.A)) (v z))
      (color (Forcing.fromRows w.A) (v z))) := by
  unfold special
  apply Test.and
  · apply Test.all
    apply Test.allNums
    let a := (Term.last arithmetic C).vup n
    let x := Numbers.last C.addVar n
    apply (x.legal a).imp
    apply Test.exNat
    exact (i.up.vup n).nup.colorT a.nup x.nup (Num.last (C.addVar.nums n))
  · apply Test.all
    apply Test.allNums
    apply Test.all
    apply Test.allNums
    apply Test.allNat
    let j := ((i.up.vup n).up.vup n).nup
    let a := (((Term.last arithmetic C).vup n).up.vup n).nup
    let x := ((Numbers.last C.addVar n).up.vup n).nup
    let b := ((Term.last arithmetic (C.addVar.nums n)).vup n).nup
    let y := (Numbers.last (C.addVar.nums n).addVar n).nup
    let k := Num.last ((C.addVar.nums n).addVar.nums n)
    exact ((j.levelT a x b y).and ((j.colorT a x k).and (j.colorT b y k))).neg

def ordinaryT (i : Tuple C v) :
    Test arithmetic C (fun w z => ordinary (Forcing.fromRows w.A) w.Y (v z)
      (tag (Forcing.fromRows w.A) (v z))) :=
  i.mono.imp ((i.tagT.imp i.susT).and (i.tagT.or i.specialT))
end Tuple

def stageT (C : Context Γ) (n : ℕ) :
    Test arithmetic C (fun w _ => stage n (Forcing.fromRows w.A) w.Y) := by
  unfold stage
  apply Test.allTuple
  exact (Tuple.last C n).ordinaryT

def treeSyntax : SyntaxFor Tree.tests :=
  (regularT initial).and ((stageT initial 1).and ((stageT initial 2).and
    ((stageT initial 3).and ((stageT initial 4).and (stageT initial 5)))))
end OmegaAD.Logic
