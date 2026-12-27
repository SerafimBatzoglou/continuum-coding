import OmegaAD.Tree

noncomputable section
namespace OmegaAD.Logic
open Continuum Value Tree Pattern
variable {Γ : Type} {C : Context Γ} {s t u : Γ → I} {n m : Γ → ℕ}

structure Num (C : Context Γ) (n : Γ → ℕ) where
  obj : Term arithmetic C (fun a => nat (n a))

namespace Num
def last (C : Context Γ) : Num C.addNat Prod.snd := ⟨Term.number _ C⟩
def up (x : Num C n) : Num C.addVar (n ∘ Prod.fst) := ⟨x.obj.up⟩
def nup (x : Num C n) : Num C.addNat (n ∘ Prod.fst) := ⟨x.obj.nup⟩
def eqT (x : Num C n) (y : Num C m) : Fact arithmetic C (fun a => n a = m a) :=
  Fact.change (x.obj.eqT y.obj) (fun _ => nat.injective.eq_iff)
def lt (x : Num C n) (y : Num C m) : Fact arithmetic C (fun a => n a < m a) :=
  Fact.change (x.obj.lt y.obj) (fun _ => nat_lt)
def zero (C : Context Γ) : Num C (fun _ => 0) := ⟨Term.zero _ C⟩
def label (x : Num C n) (a : Term arithmetic C s) :
    Fact arithmetic C (fun z => Label (s z) (n z)) :=
  Fact.implies (a.eqT (Term.zero _ C)) (x.eqT (zero C))
end Num

namespace Term
def edge (i : Term arithmetic C s) (a : Term arithmetic C t) (x : Num C n)
    (b : Term arithmetic C u) (y : Num C m) :
    Test arithmetic C (fun w z => Tree.read (Forcing.fromRows w.A)
      (s z) (t z) (n z) (u z) (m z)) :=
  ((numeral _ C 7).ixT (i.ixT (a.ixT (x.obj.ixT (b.ixT y.obj))))).cert

def typeT (i : Term arithmetic C s) : Test arithmetic C
    (fun w z => Rel.typed (Tree.read (Forcing.fromRows w.A) (s z))) := by
  unfold Rel.typed
  apply Test.all
  apply Test.allNat
  apply Test.all
  apply Test.allNat
  let a := (last arithmetic C).nup.up.nup
  let x := (Num.last C.addVar).up.nup
  let b := (last arithmetic C.addVar.addNat).nup
  let y := Num.last C.addVar.addNat.addVar
  exact (i.up.nup.up.nup.edge a x b y).imp
    (Fact.both (a.lt b) (Fact.both (x.label a) (y.label b)))

def transT (i : Term arithmetic C s) : Test arithmetic C
    (fun w z => Rel.trans (Tree.read (Forcing.fromRows w.A) (s z))) := by
  unfold Rel.trans
  apply Test.all
  apply Test.allNat
  apply Test.all
  apply Test.allNat
  apply Test.all
  apply Test.allNat
  let j := i.up.nup.up.nup.up.nup
  let a := (last arithmetic C).nup.up.nup.up.nup
  let x := (Num.last C.addVar).up.nup.up.nup
  let b := (last arithmetic C.addVar.addNat).nup.up.nup
  let y := (Num.last C.addVar.addNat.addVar).up.nup
  let c := (last arithmetic C.addVar.addNat.addVar.addNat).nup
  let z := Num.last C.addVar.addNat.addVar.addNat.addVar
  exact ((j.edge a x b y).and (j.edge b y c z)).imp (j.edge a x c z)

def linearT (i : Term arithmetic C s) : Test arithmetic C
    (fun w z => Rel.linear (Tree.read (Forcing.fromRows w.A) (s z))) := by
  unfold Rel.linear
  apply Test.all
  apply Test.allNat
  apply Test.all
  apply Test.allNat
  apply Test.all
  apply Test.allNat
  let j := i.up.nup.up.nup.up.nup
  let a := (last arithmetic C).nup.up.nup.up.nup
  let x := (Num.last C.addVar).up.nup.up.nup
  let b := (last arithmetic C.addVar.addNat).nup.up.nup
  let y := (Num.last C.addVar.addNat.addVar).up.nup
  let c := (last arithmetic C.addVar.addNat.addVar.addNat).nup
  let z := Num.last C.addVar.addNat.addVar.addNat.addVar
  exact ((j.edge a x c z).and (j.edge b y c z)).imp
    (((a.lt b).imp (j.edge a x b y)).and (Fact.implies (a.eqT b) (x.eqT y)))

def projT (i : Term arithmetic C s) : Test arithmetic C
    (fun w z => Rel.project (Tree.read (Forcing.fromRows w.A) (s z))) := by
  unfold Rel.project
  apply Test.all
  apply Test.all
  apply Test.allNat
  let a := (last arithmetic C).up.nup
  let b := (last arithmetic C.addVar).nup
  let y := Num.last C.addVar.addVar
  apply (Fact.both (a.lt b) (y.label b)).imp
  apply Test.exNat
  exact i.up.up.nup.nup.edge a.nup (Num.last C.addVar.addVar.addNat) b.nup y.nup

def extendT (i : Term arithmetic C s) : Test arithmetic C
    (fun w z => Rel.extend (Tree.read (Forcing.fromRows w.A) (s z))) := by
  unfold Rel.extend
  apply Test.all
  apply Test.allNat
  apply Test.all
  let a := (last arithmetic C).nup.up
  let x := (Num.last C.addVar).up
  let b := last arithmetic C.addVar.addNat
  apply (Fact.both (a.lt b) (x.label a)).imp
  apply Test.exNat
  exact i.up.nup.up.nup.edge a.nup x.nup b.nup (Num.last C.addVar.addNat.addVar)

def splitT (i : Term arithmetic C s) : Test arithmetic C
    (fun w z => Rel.split (Tree.read (Forcing.fromRows w.A) (s z))) := by
  unfold Rel.split
  apply Test.all
  apply Test.allNat
  apply Test.allNat
  let a := (last arithmetic C).nup.nup
  let x := (Num.last C.addVar).nup
  let n := Num.last C.addVar.addNat
  apply (x.label a).imp
  apply Test.exNat
  let y := Num.last C.addVar.addNat.addNat
  exact (n.nup.lt y).and (i.up.nup.nup.nup.edge a.nup x.nup a.nup.succ y)

def sepT (i : Term arithmetic C s) : Test arithmetic C
    (fun w z => Rel.hausdorff (Tree.read (Forcing.fromRows w.A) (s z))) := by
  unfold Rel.hausdorff
  apply Test.all
  apply Test.allNat
  apply Test.allNat
  let c := (last arithmetic C).nup.nup
  let x := (Num.last C.addVar).nup
  let y := Num.last C.addVar.addNat
  apply (Fact.both c.limit (Fact.not (x.eqT y))).imp
  apply Test.ex
  apply Test.exNat
  let a := (last arithmetic C.addVar.addNat.addNat).nup
  let n := Num.last C.addVar.addNat.addNat.addVar
  let j := i.up.nup.nup.up.nup
  exact (j.edge a n c.up.nup x.up.nup).and (j.edge a n c.up.nup y.up.nup).neg

def normalT (i : Term arithmetic C s) : Test arithmetic C
    (fun w z => Rel.normal (Tree.read (Forcing.fromRows w.A) (s z))) :=
  i.typeT.and (i.transT.and (i.linearT.and (i.projT.and (i.extendT.and (i.splitT.and i.sepT)))))

end Term

def regularT (C : Context Γ) :
    Test arithmetic C (fun w _ => Tree.regular (Tree.read (Forcing.fromRows w.A))) := by
  unfold Tree.regular
  apply Test.all
  exact (Term.last arithmetic C).normalT
end OmegaAD.Logic
