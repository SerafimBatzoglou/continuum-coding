module

public import Continuum.TowerProgram

/-! # The concrete bounded matrix at finite height and its interpretation -/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Tower
open Cardinal

variable {m i : ℕ}

namespace Syntax
open Language Template
variable {Γ : Type 1} {C : Context m Γ}

abbrev Arguments (m) := Index m × V m × Bool

abbrev inputs (m) : Context m (Arguments m) :=
  ⟨Params m,fun z => args (trueAt m) (atIndex z.1).val z.2.1
    (bit m z.2.2) (atIndex z.1).val⟩

def cards (m) : Cards (inputs m) :=
  fun i h => ⟨.inl ⟨i,Nat.lt_succ_of_le h⟩,fun _ => rfl⟩

def indexTerm (m) : (inputs m).Term (fun z => idx z.1) :=
  let x : (inputs m).Ref (fun z => (atIndex z.1).val) := ⟨.inr .index,fun _ => rfl⟩
  x.term.congr fun z => Subtype.ext (value_at z.1)

/-- Reserve the graph's certificate slot for the single existential.
The dummy argument in the context is a copy of the index. -/
def wire : Option (Params m) → Params m
  | none => .inr .proof
  | some (.inr .proof) => .inr .index
  | some a => a

variable {n : ℕ} (h : 2 ≤ n+1)

def compile (h : 2 ≤ n+1) : (inputs (n+1)).Code
    (fun z => Tower.Graph E z.1 (view z.2.1) z.2.2) :=
  program h (cards _) Prod.fst (indexTerm _) (x := fun z => z.2.1)
    ⟨.inr .x,fun _ => rfl⟩ (fun z => z.2.2) ⟨.inr .bit,fun _ => rfl⟩

def matrix := (compile h).formula.check.rename wire

theorem matrix_iff (b : Index (n+1)) (x : V (n+1)) (d : Bool) :
    (∃ w, (matrix h).eval mem (args (trueAt (n+1)) (atIndex b).val x (bit (n+1) d) w)) ↔
      Tower.Graph E b (view x) d := by
  refine Iff.trans (exists_congr fun w => ?_) ((compile h).correct (b,x,d))
  rw [matrix,Matrix.eval_rename]
  have eq : args (trueAt (n+1)) (atIndex b).val x (bit (n+1) d) w ∘ wire =
      Matrix.add ((inputs (n+1)).env (b,x,d)) w := by
    funext z
    rcases z with (_|i|j)
    · rfl
    · rfl
    · cases j <;> rfl
  rw [eq]

theorem bit_cases (d : V m) :
    (Empty mem d ∨ UnitBit mem d) ↔ ∃ s, d = bit m s := by
  rw [empty_iff,unit_iff]
  constructor
  · rintro (h|h)
    · exact ⟨false,Subtype.ext (h.trans bit_false.symm)⟩
    · exact ⟨true,Subtype.ext (h.trans bit_true.symm)⟩
  · rintro ⟨_|_,rfl⟩
    · exact Or.inl bit_false
    · exact Or.inr bit_true

theorem graph_iff (b : Index (n+1)) (x d : V (n+1)) :
    G (matrix h) (atIndex b).val x d ↔ Checks.Subset mem x (top (n+1)) ∧
      ∃ s, d = bit (n+1) s ∧ Tower.Graph E b (view x) s := by
  constructor
  · rintro ⟨w,_,sub,ok,check⟩
    obtain ⟨s,rfl⟩ := (bit_cases _).mp ok
    exact ⟨sub,s,rfl,(matrix_iff h b x s).mp ⟨w,check⟩⟩
  · rintro ⟨sub,s,rfl,g⟩
    obtain ⟨w,check⟩ := (matrix_iff h b x s).mpr g
    exact ⟨w,(atIndex b).property,sub,(bit_cases _).mpr ⟨s,rfl⟩,check⟩

end Syntax
end Continuum.FiniteHeight.Tower
end
