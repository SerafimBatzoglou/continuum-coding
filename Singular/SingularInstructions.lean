import SingularRankSyntax
import SingularRead
noncomputable section
namespace Singular.Ranks
open Continuum Language Godel Syntax Cardinal Ordinal
variable {W : Type 1} {α : Type} {v : Env W α} {a b c d x y z : W → Z}

def Next (x y : Z) := x ∈ y ∧ x ⊆ y ∧ ∀ u ∈ y, u = x ∨ u ∈ x
theorem next_iff (x y : Z) : Next x y ↔ y = insert x x := by
  constructor
  · rintro ⟨m,h,k⟩
    ext u
    rw [ZFSet.mem_insert_iff]
    exact ⟨k _,fun g => g.elim (fun e => e.symm ▸ m) fun t => h t⟩
  · rintro rfl
    exact ⟨by simp,fun _ m => ZFSet.mem_insert_iff.mpr (Or.inr m),
      fun _ m => ZFSet.mem_insert_iff.mp m⟩

theorem synNum (n : ℕ) (s : Term v a) :
    Built v (fun w => a w = (n : Ordinal.{0}).toZFSet) := by
  induction n generalizing W α with
  | zero =>
    simp only [Nat.cast_zero,toZFSet_zero]
    have g : Built v (fun w => ∀ y ∈ a w, ¬ y = y) := by buildMatrix
    simpa only [not_true_eq_false,Read.empty_iff] using g
  | succ n ih =>
    have g : Built v (fun w => ∃ t ∈ a w, t = (n : Ordinal.{0}).toZFSet ∧ Next t (a w)) := by
      apply one s
      apply both
      · exact ih (last _)
      unfold Next
      buildMatrix
    have h (u : Z) : (∃ t ∈ u, t = (n : Ordinal.{0}).toZFSet ∧ Next t u) ↔
        u = ((n+1 : ℕ) : Ordinal.{0}).toZFSet := by
      rw [Nat.cast_add,Nat.cast_one,toZFSet_add_one]
      constructor
      · rintro ⟨t,_,rfl,p⟩
        exact (next_iff ..).mp p
      · rintro rfl
        exact ⟨_,by simp,rfl,(next_iff ..).mpr rfl⟩
    obtain ⟨f,l⟩ := g
    exact ⟨f,fun w => (l w).trans (h _)⟩

theorem synFour (F : Matrix Slot) (i : Term v a) (j : Term v b) (k : Term v c)
    (l : Term v d) :
    Built v (fun w => F.eval belongs (slots (a w) (b w) (c w) (d w))) := by
  obtain ⟨r,A⟩ := i
  obtain ⟨s,B⟩ := j
  obtain ⟨t,C⟩ := k
  obtain ⟨u,D⟩ := l
  refine ⟨F.rename (slots r s t u),fun w => ?_⟩
  have e : v w ∘ slots r s t u = slots (a w) (b w) (c w) (d w) := by
    funext q
    cases q <;> simp only [Function.comp_apply,slots,A,B,C,D]
  rw [Matrix.eval_rename,e]

def StageTest (e i z t : Z) :=
  (checkM Slot.k Slot.b Slot.x Slot.w).eval belongs (slots e i z t)

def Calc (i : Op) (H u t z : Z) :=
  (opM i Slot.k Slot.b Slot.x Slot.w).eval belongs (slots H u t z)

theorem stage_test (e i z : Z) : (∃ t, StageTest e i z t) ↔ i.IsOrdinal ∧ z = stage e i := by
  simp only [StageTest,checkEval,slots]
  exact certificate ..

theorem calc_iff (i : Op) {H u t z : Z} (h : House H) (l : u ∈ H) (m : t ∈ H) (k : z ∈ H) :
    Calc i H u t z ↔ z = op i u t :=
  evalOp i Slot.k Slot.b Slot.x Slot.w (slots H u t z) h l m k

def Num (n : ℕ) := (n : Ordinal.{0}).toZFSet
def Tag (a : Z) (i : Op) :=
  a = Num (number i) ∨ (i = .pair ∧ ¬∃ j, a = Num (number j))

variable {μ : Cardinal.{0}} (inf : ℵ₀ ≤ μ)
theorem tag_iff (a : I μ) (i : Op) : Tag (pt a) i ↔ readOp inf a = i := by
  have e (j : Op) : pt a = Num (number j) ↔ symbol inf j = a := by
    unfold Num
    rw [← pt_nat inf,pt_inj.eq_iff,eq_comm]
    rfl
  simp only [Tag,e]
  by_cases h : ∃ j, symbol inf j = a
  · obtain ⟨j,rfl⟩ := h
    rw [readEq]
    exact ⟨fun d => (symbol inf).injective (d.resolve_right
      (fun k => k.2 ⟨_,rfl⟩)).symm,fun e => Or.inl (congrArg _ e.symm)⟩
  · rw [readOp,dite_eq_right h]
    exact ⟨fun g => (g.resolve_left (fun e => h ⟨_,e⟩)).1.symm,
      fun e => Or.inr ⟨e.symm,h⟩⟩

theorem synConstant (p : Prop) (k : Term v a) : Built v (fun _ => p) := by
  obtain ⟨i,_⟩ := k
  by_cases h : p
  · exact ⟨.eq i i,fun _ => by simp [h]⟩
  exact ⟨.neg (.eq i i),fun _ => by simp [h]⟩

theorem someOp (k : Term v a) {P : W → Op → Prop}
    (h : ∀ i, Built v (fun w => P w i)) : Built v (fun w => ∃ i, P w i) := by
  obtain ⟨j,_⟩ := k
  unfold Built at h
  choose f hf using h
  refine ⟨anyOp j f,fun w => ?_⟩
  rw [anyEval]
  exact exists_congr fun i => hf i w

theorem synTag (i : Op) (k : Term v a) : Built v (fun w => Tag (a w) i) := by
  unfold Tag
  apply either (synNum _ k)
  apply both (synConstant _ k)
  apply no
  apply someOp k
  exact fun j => synNum (number j) k

end Singular.Ranks
end
