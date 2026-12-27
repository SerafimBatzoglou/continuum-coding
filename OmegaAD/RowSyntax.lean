import OmegaAD.Binders

/-! A formula for the entire marker test. The certificate is read through A.
All coordinates are terms, and all quantifiers here range over the ordinal. -/
noncomputable section
namespace OmegaAD.Logic
open Continuum Value Forcing

def World.A (w : World) : Forcing.Name w.P := w.unary .set
def World.Y (w : World) : Forcing.Name w.P := w.unary (.u .y)

variable {Γ : Type} {C : Context Γ} {g : Guard} [HasPair g]
    {s t u v : Γ → I}

namespace Term
def readT (a : Term g C s) : Test g C (fun w x => Read coords w.A (s x)) := by
  unfold Read
  apply Test.ex
  exact (a.up.markT (last g C) true).mem .set

def cert (a : Term g C s) : Test g C (fun w x => fromRows w.A (s x)) :=
  (a.ixT (numeral g C 0)).readT

def quadT (a : Term g C s) (b : Term g C t) (c : Term g C u) (d : Term g C v) :
    Test g C (fun w x => quad (fromRows w.A) (s x) (t x) (u x) (v x)) :=
  ((numeral g C 4).ixT (a.ixT (b.ixT (c.ixT d)))).cert

def fieldT (tag : ℕ) (a : Term g C s) (b : Term g C t) :
    Test g C (fun w x => data (fromRows w.A) tag (s x) (t x)) :=
  quadT (numeral g C 3) (numeral g C 5) (numeral g C 6)
    (((numeral g C tag).ixT (a.ixT b)).plus 7)

def agreeT (tag : ℕ) (i : Term g C s) (a : Term g C t) :
    Test g C (fun w x => agree w.A tag (s x) (t x)) := by
  unfold agree
  apply Test.ball
  · exact (last g C).lt a.up
  · exact (last g C).readT.bi (fieldT tag i.up (last g C))

def outside (z : Term g C s) :
    Fact g C (fun x => s x ∉ Set.range coords.mark) := by
  let a := last g C
  let i := last g C.addVar
  let r (x : Γ) (b j : I) : Prop :=
    coords.mark (b,j,false) ≠ s x ∧ coords.mark (b,j,true) ≠ s x
  let f : Fact g C.addVar.addVar (fun x => r x.1.1 x.1.2 x.2) :=
    Fact.both (Fact.not ((a.up.markT i false).eqT z.up.up))
      (Fact.not ((a.up.markT i true).eqT z.up.up))
  let d := Fact.each (C := C.addVar) (F := fun x j => r x.1 x.2 j) f
  let b := Fact.each (C := C) (F := fun x b => ∀ j, r x b j) d
  apply Fact.change b
  intro x
  constructor
  · rintro h ⟨⟨b,j,t⟩,e⟩
    cases t
    · exact (h b j).1 e
    · exact (h b j).2 e
  · exact fun h b j => ⟨fun e => h ⟨(b,j,false),e⟩,fun e => h ⟨(b,j,true),e⟩⟩
end Term

def totalT (g : Guard) [HasPair g] (C : Context Γ) :
    Test g C (fun w _ => totalRows w.A) := by
  unfold totalRows
  apply Test.all
  apply Test.ex
  apply Test.boolEx
  intro t
  exact ((Term.last g C).up.markT (Term.last g C.addVar) t).mem .set

def controlT (g : Guard) [HasPair g] (C : Context Γ) :
    Test g C (fun w _ => control w.A) := by
  unfold Forcing.control
  apply Test.all
  apply Test.all
  apply Test.boolAll
  intro t
  let a := (Term.last g C).up
  let i := Term.last g C.addVar
  exact ((a.markT i t).mem .set).imp
    (((Term.fieldT 0 i a).and (Term.agreeT 1 i a)).and
      (a.readT.bi (Test.constant g _ (t = true))))

def remainderT (g : Guard) [HasPair g] (C : Context Γ) (on : Bool) :
    Test g C (fun w _ => remainder on w.A) := by
  unfold remainder
  apply Test.ball
  · exact (Term.last g C).outside
  · let x := Term.last g C
    exact (x.mem .set).bi ((Test.constant g _ (on = true)).and
      (x.limit.and (Term.agreeT 2 x x)))

def rowsT (g : Guard) [HasPair g] (C : Context Γ) (on : Bool) :
    Test g C (fun w _ => Rows on w.A) :=
  (totalT g C).and ((controlT g C).and (remainderT g C on))

end OmegaAD.Logic
