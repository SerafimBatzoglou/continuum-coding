import OmegaAD.Mask

noncomputable section
namespace OmegaAD.Logic
open Continuum Value Pattern
variable {Γ : Type} {C : Context Γ} {s t u v : Γ → I}

namespace Term
def even (x : Term arithmetic C s) :
    Fact arithmetic C (fun a => odd (s a) = false) :=
  Fact.change (Fact.not x.oddT) (fun _ => by simp)

def same (x : Term arithmetic C s) (y : Term arithmetic C t) :
    Fact arithmetic C (fun a => odd (s a) = odd (t a)) :=
  Fact.change (Fact.iffT x.oddT y.oddT) (fun _ => by simp)

def four (a : Term arithmetic C s) (b : Term arithmetic C t)
    (c : Term arithmetic C u) (d : Term arithmetic C v) :
    Fact arithmetic C (fun x => Four (s x) (t x) (u x) (v x)) :=
  Fact.both (a.lt b) (Fact.both (b.lt c) (c.lt d))

def freeT (a : Term arithmetic C s) (b : Term arithmetic C t) (c : Term arithmetic C u) :
    Fact arithmetic C (fun x => freeQ (s x) (t x) (u x)) :=
  Fact.both a.oddT (Fact.both b.oddT c.even)

def pureT (a : Term arithmetic C s) (b : Term arithmetic C t)
    (c : Term arithmetic C u) (d : Term arithmetic C v) :
    Fact arithmetic C (fun x => pureQ (s x) (t x) (u x) (v x)) :=
  Fact.either (Fact.both (a.same b) (Fact.both (a.same c) (a.same d)))
    (Fact.either (Fact.both a.oddT (Fact.both b.even (Fact.both c.oddT d.even)))
    (Fact.either (Fact.both a.oddT (Fact.both b.even (Fact.both c.even d.oddT)))
    (Fact.either (Fact.both a.even (Fact.both b.even (Fact.both c.oddT (Fact.both d.oddT a.start))))
      (Fact.both (Fact.not (a.same b)) (Fact.both c.oddT
        (Fact.both d.oddT (a.succ.eqT b)))))))

end Term

def maskT (C : Context Γ) :
    Test arithmetic C (fun w _ => mask (Forcing.fromRows w.A)) := by
  unfold mask
  apply Test.all
  apply Test.all
  apply Test.all
  apply Test.all
  let a := (Term.last arithmetic C).up.up.up
  let b := (Term.last arithmetic C.addVar).up.up
  let c := (Term.last arithmetic C.addVar.addVar).up
  let d := Term.last arithmetic C.addVar.addVar.addVar
  exact (Fact.both (a.four b c d) (Fact.not (a.freeT b c))).imp
    ((a.quadT b c d).bi (a.pureT b c d))
end OmegaAD.Logic
