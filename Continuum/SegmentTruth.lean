import Continuum.SegmentSentence

/-! # The set graph yields the closed assertion on the entire power set -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Relative
open Cardinal Language SmallName SmallName.Internal Value bSet Fol
open Preparation StationaryName Large
open Values (Jech32 Jech615)
open Template Raised Raised.ListAt

variable {P : Type} [Preorder P] [Nonempty P] {m n : ℕ}

variable {K E : Obj P} {φ : Existential Bool}

omit [Nonempty P] in
theorem imp_one {x y : Value P} (l : x ≤ y) : ⊤ ≤ (x ⟹ y) :=
  fun _ _ => (imp_at ..).mpr (fun q _ => l q)

def names (E K : Obj P) : Translate.Env P 2 := DVec.cons E (DVec.cons K DVec.nil)

theorem ordered_value (a : PowerOrder K E φ) : ⊤ ≤ evalF (names E K) orderedF := by
  simp only [orderedF,and_value,all_value,imp_value,edge_value,sub_value,not_value,
    eq_value,or_value]
  refine le_inf ?_ (le_inf ?_ (le_inf ?_ ?_))
  · exact le_iInf fun x => le_iInf fun y => imp_one (a.domain x y)
  · exact le_iInf fun x => le_iInf fun y => imp_one (a.strict x y)
  · exact le_iInf fun x => le_iInf fun y => le_iInf fun z => imp_one (a.trans x y z)
  · exact le_iInf fun x => le_iInf fun y => imp_one (a.linear x y)

theorem least_value (a : PowerOrder K E φ) : ⊤ ≤ evalF (names E K) leastF := by
  simp only [leastF,all_value,imp_value,ex_value,and_value,sub_value,mem_value,not_value,edge_value]
  exact le_iInf fun S => imp_one (a.least S)

theorem good_value (a : PowerOrder K E φ) : ⊤ ≤ evalF (names E K) (goodF φ) := by
  simp only [goodF,bd_biimp,all_value,and_value,imp_value,ask_value,ex_value,sub_value,mem_value,
    edge_value]
  exact le_iInf fun A => le_inf (imp_one (a.good A).le) (imp_one (a.good A).ge)

theorem witness_value (a : PowerOrder K E φ)
    (k : evalF (P := P) (DVec.cons K DVec.nil) (level m 0) = ⊤) :
    boolean_realize_sentence (_root_.V (Value P)) (witness m φ) = ⊤ := by
  apply top_unique
  change ⊤ ≤ evalF (P := P) DVec.nil _
  rw [witness,ex_value]
  refine le_iSup_of_le K ?_
  rw [and_value,k,ex_value]
  refine le_inf le_rfl (le_iSup_of_le E ?_)
  rw [and_value,and_value]
  exact le_inf (ordered_value a) (le_inf (least_value a) (good_value a))

def segments (h : 3 ≤ n+2) := Prefix.formula (Lookup.project (Unified.fixedMatrix h))

theorem closed_good {h : 3 ≤ n+2} (c : Conclusions h P) :
    boolean_realize_sentence (_root_.V (Value P)) (witness (n+1) (segments h)) = ⊤ := by
  obtain ⟨E,e⟩ := power_order (fun p => (c.orders p).1)
  apply witness_value e
  rw [c.levels.identify (by omega)]
  exact top_unique fun p _ => eq_refl _ p

end Continuum.FiniteHeight.Relative
end
