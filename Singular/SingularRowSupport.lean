import SingularRowClosure
noncomputable section
namespace Singular.Rows
open Continuum Language Godel Syntax Cardinal Ordinal Ranks SingularProduct Read
open LevelTree
variable {n : ℕ} {M U : Z}
abbrev Family (n : ℕ) := Labels n → LevelTree (ht n)
abbrev Builds {n : ℕ} (L P : Z) (T : Family n) := ∀ i, Models L P (label i) (T i)
def Support (M t U : Z) := (¬FitsIn M t U) ∧ ∀ i ∈ U, Label M t i
def support (u : Set (Labels n)) := ZFSet.range fun i : u => label i.val
theorem supp_iff {u : Set (Labels n)} {i : Z} :
    i ∈ support u ↔ ∃ j : u, label j.val = i := ZFSet.mem_range

theorem allSupport {u : Set (Labels n)} {P : Z → Prop} :
    (∀ i ∈ support u, P i) ↔ ∀ j : u, P (label j.val) := by
  constructor
  · exact fun h j => h _ (supp_iff.mpr ⟨j,rfl⟩)
  · intro h i m
    obtain ⟨j,rfl⟩ := supp_iff.mp m
    exact h j

variable (l : Local K M)
include l
theorem support_iff : (U ∈ M ∧ Support M (widthSet n) U) ↔
    ∃ u : Set (Labels n), #u < width n ∧ support u = U := by
  constructor
  · rintro ⟨m,t,h⟩
    let u : Set (Labels n) := {i | label i ∈ U}
    let f (i : u) := (Height.enum U).symm ⟨label i.val,i.property⟩
    have inj : Function.Injective f := by
      intro i j e
      exact Subtype.ext (labelsInj (congrArg Subtype.val ((Height.enum U).symm.injective e)))
    refine ⟨u,(mk_le_of_injective inj).trans_lt ((narrow l m).mp t),?_⟩
    ext i
    rw [supp_iff]
    constructor
    · rintro ⟨j,rfl⟩
      exact j.property
    · intro g
      obtain ⟨j,rfl⟩ := (label_iff l i).mp (h _ g)
      exact ⟨⟨j,g⟩,rfl⟩
  · rintro ⟨u,s,rfl⟩
    have m : support u ∈ M :=
      incl l (gather _ (s.le.trans (widthBound _)) fun j => labelSmall j.val)
    have c := ZFSet.lift_card_range_le (f := fun i : u => label i.val)
    simp only [Cardinal.lift_id] at c
    exact ⟨m,(narrow l m).mpr (c.trans_lt s),allSupport.mpr fun j =>
      (label_iff l _).mpr ⟨j.val,rfl⟩⟩

theorem forSupports {P : Z → Prop} :
    (∀ U ∈ M, Support M (widthSet n) U → P U) ↔
    ∀ u : Set (Labels n), #u < width n → P (support u) := by
  constructor
  · intro g u h
    obtain ⟨a,b⟩ := (support_iff l).mpr ⟨u,h,rfl⟩
    exact g _ a b
  · intro g U m h
    obtain ⟨u,s,rfl⟩ := (support_iff l).mp ⟨m,h⟩
    exact g u s

omit l
variable {W : Type 1} {α : Type} {v : Env W α} {a b c : W → Z}
theorem synSupport (i : Term v a) (j : Term v b) (k : Term v c) :
    Built v (fun w => Support (a w) (b w) (c w)) := by
  unfold Support
  repeat' rowStep

end Singular.Rows
end
