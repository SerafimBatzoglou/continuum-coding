import OmegaAD.RowSyntax

/-! A single arbitrary set Y suffices. Only its trace on the ordinal is
consulted, so the input need not itself be a set of ordinals. -/
noncomputable section
namespace OmegaAD.Logic
open Continuum Value Forcing Set
variable {Γ : Type} {s : Γ → I} {C : Context Γ} {g : Guard}

def unboundedT (g : Guard) (C : Context Γ) (R : Port) :
    Test g C (fun w _ => Unbounded (w.unary R)) := by
  unfold Forcing.Unbounded
  apply Test.all
  apply Test.bex
  · exact (Term.last g C).up.le (Term.last g _)
  · exact (Term.last g C.addVar).mem R

def Term.lowerY (x : Term g C s) :
    Test g C (fun w a => ⨆ j : Iio (s a), w.Y j.val) := by
  apply Test.bex
  · exact (Term.last g C).lt x.up
  · exact (Term.last g C).mem (.u .y)

def Term.cofY (x : Term g C s) :
    Test g C (fun w a => ⨅ j, ⨅ _ : j < s a, ⨆ k : Ioo j (s a), w.Y k.val) := by
  apply Test.ball
  · exact (Term.last g C).lt x.up
  · apply Test.bex
    · let j := Term.last g C
      let k := Term.last g C.addVar
      exact Fact.both (j.up.lt k) (k.lt x.up.up)
    · exact (Term.last g C.addVar).mem (.u .y)

def clubT (g : Guard) (C : Context Γ) :
    Test g C (fun w _ => ClubValue w.Y) := by
  unfold ClubValue
  apply Test.and (unboundedT g C (.u .y))
  apply Test.all
  let x := Term.last g C
  exact (x.lowerY.and x.cofY).imp (x.mem (.u .y))

def statClause {P : Type} [Preorder P] (on : Bool) (A Y : Forcing.Name P) :=
  if on then (ClubValue Y)ᶜ ⊔ ⨆ i, A i ⊓ Y i else ⊤

def statT (g : Guard) (C : Context Γ) (on : Bool) :
    Test g C (fun w _ => statClause on w.A w.Y) := by
  cases on
  · exact Test.trivial _ _
  · simp only [statClause,↓reduceIte]
    apply (clubT g C).imp
    apply Test.ex
    let x := Term.last g C
    exact (x.mem .set).and (x.mem (.u .y))

theorem statClause_all {P : Type} [Preorder P] (on : Bool) (A : Forcing.Name P) :
    (⨅ Y, statClause on A Y) = if on then Stat A else ⊤ := by
  cases on <;> simp [statClause,Stat]

end OmegaAD.Logic
