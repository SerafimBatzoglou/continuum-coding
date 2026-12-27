import SingularRanks
noncomputable section
namespace Singular.Ranks
open Continuum Cardinal Ordinal Godel
variable {μ : Cardinal.{0}} (inf : ℵ₀ ≤ μ)

def number : Op ↪ ℕ where
  toFun i := match i with
    | .pair => 0 | .prod => 1 | .rel => 2 | .diff => 3 | .cap => 4
    | .union => 5 | .dom => 6 | .inv => 7 | .swap => 8 | .rot => 9
  inj' := by intro i j; cases i <;> cases j <;> simp

def symbol := number.trans (Packing.nat inf)
def readOp (a : I μ) : Op := by
  classical
  exact if h : ∃ i, symbol inf i = a then h.choose else .pair

theorem readEq (i : Op) : readOp inf (symbol inf i) = i := by
  have h : ∃ j, symbol inf j = symbol inf i := ⟨i,rfl⟩
  rw [readOp,dite_eq_left h]
  exact (symbol inf).injective h.choose_spec

def run (i : I μ) (rec : ∀ j : I μ, j < i → Z) :=
  let q := parse inf i
  let x := q.2.2.1
  let y := q.2.2.2
  if h : x < i ∧ y < i ∧ q.1 ≠ Packing.nat inf 10 then
    op (readOp inf q.1) (rec x h.1) (rec y h.2.1)
  else stage ∅ (pt x)

def listing : I μ → Z := wellFounded_lt.fix (C := fun _ => Z) (run inf)
theorem unfoldListing (i : I μ) : listing inf i = run inf i (fun j _ => listing inf j) :=
  WellFounded.fix_eq _ _ _
theorem atQuad (a b x y : I μ) :
    listing inf ((quad inf).rank (a,b,x,y)) =
      if x < (quad inf).rank (a,b,x,y) ∧ y < (quad inf).rank (a,b,x,y) ∧
          a ≠ Packing.nat inf 10 then
        op (readOp inf a) (listing inf x) (listing inf y)
      else stage ∅ (pt x) := by
  rw [unfoldListing,run]
  simp only [parse_rank,dite_eq_ite]

def Listed (z : Z) := ∃ i, listing inf i = z

theorem stageListed (x : I μ) : Listed inf (stage ∅ (pt x)) := by
  refine ⟨(quad inf).rank (Packing.nat inf 10,x,x,x),?_⟩
  simp [atQuad]

theorem listedEmpty : Listed inf ∅ := by
  have g := stageListed inf (Packing.nat inf 0)
  have e : stage (∅ : Z) ∅ = ∅ := by ext; simp [stage_mem]
  simpa only [pt_nat,Nat.cast_zero,toZFSet_zero,e] using g

theorem listedStable : Stable (Listed inf) := by
  rintro i _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  let a := symbol inf i
  obtain ⟨b,l⟩ := larger inf (max x y)
  let r := (quad inf).rank (a,b,x,y)
  have bl : b ≤ r := (le_max_of_le_right (le_max_left _ _)).trans
    (peak_le inf (a,b,x,y))
  have h : x < r ∧ y < r ∧ a ≠ Packing.nat inf 10 := by
    refine ⟨(le_max_left _ _).trans_lt (l.trans_le bl),(le_max_right _ _).trans_lt
      (l.trans_le bl),(Packing.nat inf).injective.ne ?_⟩
    cases i <;> decide
  refine ⟨r,?_⟩
  rw [atQuad,ite_eq_left h,show readOp inf a = _ from readEq inf i]

include inf in
theorem siteStable : Stable (fun x => x ∈ site μ) := by
  intro i x y hx hy
  obtain ⟨a,u,x'⟩ := stage_mem.mp hx
  obtain ⟨b,v,y'⟩ := stage_mem.mp hy
  obtain ⟨r,rfl⟩ := pt_onto u
  obtain ⟨s,rfl⟩ := pt_onto v
  obtain ⟨t,h⟩ := larger inf (max r s)
  exact extendStage (pt_in t) (step_mem.mpr (.inr (.inr (.inr (.inr
    ⟨x,extendStage (pt_lt.mpr ((le_max_left _ _).trans_lt h)) x',
     y,extendStage (pt_lt.mpr ((le_max_right _ _).trans_lt h)) y',i,rfl⟩)))))

theorem listing_mem (i : I μ) : listing inf i ∈ site μ := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [unfoldListing,run]
    split
    · rename_i h
      exact siteStable inf _ _ _ (ih _ h.1) (ih _ h.2.1)
    · exact extendStage (pt_in _) (step_mem.mpr (.inr (.inl rfl)))

theorem list_iff (x : Z) : Listed inf x ↔ x ∈ site μ := by
  refine ⟨?_,fun m => generate (listedStable inf) (listedEmpty inf) (stageListed inf) m⟩
  rintro ⟨i,rfl⟩
  exact listing_mem inf i

end Singular.Ranks
end
