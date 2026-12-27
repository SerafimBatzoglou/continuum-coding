import OmegaAD.LiteralPrefix

/-! The universal variables are shared by the checks. In particular, testing
stationarity does not put another alternating block over the certificate. -/
noncomputable section
namespace OmegaAD.Logic
open Continuum Value Language SmallName Forcing

structure Certificate (V : Clause) where
  test : Test paired initial (fun w _ => V (fromRows w.A) w.pack)

def wrap (V : Clause) (on : Bool) : Clause :=
  fun A b => V (fromRows A) b ⊓ (Rows on A ⊓ statClause on A b.Y)

namespace Certificate
variable {V : Clause} {P : Type} [Preorder P] (d : Certificate V)

def compile (on : Bool) : Logic.Compiled (wrap V on) :=
  ⟨d.test.and ((rowsT paired initial on).and (statT paired initial on))⟩

def formula (on : Bool) : PiOne := (d.compile on).universal

theorem shares (V : Clause) (on : Bool) (A : Forcing.Name P) :
    applyClause (wrap V on) A = familyValue (applyClause V) on A := by
  rw [familyValue,← statClause_all]
  apply Value.ext
  intro p
  simp only [applyClause,wrap,all_at,inf_at]
  constructor
  · intro h
    have hit (Y : Forcing.Name P) := (h ⟨Y,Y,Y,Y⟩).2
    exact ⟨fun b => (h b).1,(hit A).1,fun Y => (hit Y).2⟩
  · exact fun h b => ⟨h.1 b,h.2.1,h.2.2 b.Y⟩

theorem literal (on : Bool) (X : Literal.V) :
    (d.formula on).holds height.toZFSet X ↔
    Checks.Subset belongs X height.toZFSet ∧
      (familyValue (applyClause V) on (Literal.trace X)).atCond () := by
  rw [formula,Literal.holds_iff,shares]

theorem boolean [Nonempty P] (on : Bool) (A : Forcing.Name P) :
    (d.formula on).truth (ground P height) ((Boolean.pts P).write A) =
      familyValue (applyClause V) on A := by
  rw [formula,Boolean.truth_name,shares]

def members [Nonempty P] (on : Bool) : Predicate P :=
  fun A => (d.formula on).truth (ground P height) ((Boolean.pts P).write A)

theorem result [Nonempty P] (r : Result (applyClause (P := P) V)) :
    (∀ on, AD (d.members (P := P) on) = ⊤ ∧ Full (d.members (P := P) on)) ∧
    AllStat (d.members (P := P) true) = ⊤ := by
  have e : (d.members (P := P)) = familyValue (applyClause V) :=
    funext fun on => funext fun A => d.boolean on A
  rw [e]
  exact r

end Certificate
end OmegaAD.Logic
