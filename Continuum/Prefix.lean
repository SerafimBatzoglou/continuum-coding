module

public import Continuum.Catalog
public import Continuum.Ideal

/-! # The formula for exact ranges of proper prefixes -/

@[expose] public section
namespace Continuum.FiniteHeight.Prefix
open Language Template Cardinal Ordinal

variable {m : ℕ} {W : Type 1} {α : Type} (p : Existential Entry)

def atRow (k b x w : α) := p.check.rename (Matrix.add (entry k b x) w)

theorem atRow_eval (R : W → W → Prop) (v : α → W) (k b x w : α) :
    (atRow p k b x w).eval R v ↔
      p.check.eval R (Matrix.add (entry (v k) (v b) (v x)) (v w)) := by
  have e : v ∘ Matrix.add (entry k b x) w =
      Matrix.add (entry (v k) (v b) (v x)) (v w) := by
    funext i
    rcases i with _|(_|_|_) <;> rfl
  rw [atRow,Matrix.eval_rename,e]

def both (k A b bag : α) : Matrix α :=
  let key := some (some (some k))
  let dom := Matrix.all b (Matrix.ex (some A) (Matrix.ex (some (some bag))
    (atRow p key (some (some none)) (some none) none)))
  let ran := Matrix.all A (Matrix.ex (some b) (Matrix.ex (some (some bag))
    (atRow p key (some none) (some (some none)) none)))
  dom.and ran

def Row (R : W → W → Prop) (k bag i x : W) :=
  ∃ w, R w bag ∧ p.check.eval R (Matrix.add (entry k i x) w)

def Both (R : W → W → Prop) (k A b bag : W) :=
  (∀ i, R i b → ∃ x, R x A ∧ Row p R k bag i x) ∧
  (∀ x, R x A → ∃ i, R i b ∧ Row p R k bag i x)

theorem both_eval (R : W → W → Prop) (v : α → W) (k A b bag : α) :
    (both p k A b bag).eval R v ↔ Both p R (v k) (v A) (v b) (v bag) := by
  simp only [both,Both,Row,Matrix.eval_and,Matrix.eval_all,Matrix.eval_ex,atRow_eval,
    Matrix.add_none,Matrix.add_some]

def formula : Existential Bool :=
  let k := some (some (some false))
  let A := some (some (some true))
  let b : Option (Option (Option Bool)) := some none
  let bag := some (some none)
  ⟨Matrix.ex none (Matrix.ex (some none)
    ((Matrix.ordinal b).and ((Matrix.inj b k none).and (both p k A b bag))))⟩

theorem formula_eval (R : W → W → Prop) (k A bag : W) :
    (formula p).check.eval R (Matrix.add (Ideal.inputs k A) bag) ↔
      ∃ b, R b bag ∧ ∃ f, R f bag ∧ Checks.Ord R b ∧ Checks.Inj R b k f ∧
        Both p R k A b bag := by
  simp only [formula,Matrix.eval_ex,Matrix.eval_and,Matrix.eval_ordinal,Matrix.eval_inj,
    both_eval,Matrix.add_none,Matrix.add_some]
  rfl

theorem below (j i : Index m) :
    mem (atIndex j).val (atIndex i).val ↔ j < i := by
  rw [mem,value_at,value_at,toZFSet_mem_toZFSet_iff,typein_lt_typein]

theorem all_below {i : Index m} {b : ZFSet.{0}} (h : b ∈ (atIndex i).val.val) :
    ∃ j : Index m, j < i ∧ (atIndex j).val.val = b := by
  let a : V m := ⟨b,(atIndex i).val.property.mem h⟩
  have ord : Checks.Ord mem a := by
    apply (ordinal_iff a).mpr
    exact ((ordinal_iff _).mp (atIndex i).property).mem h
  let j := ordinalIndex m ⟨a,ord⟩
  have eq : (atIndex j).val = a :=
    congrArg Subtype.val ((ordinalIndex m).symm_apply_apply ⟨a,ord⟩)
  exact ⟨j,(below _ _).mp (by rw [eq]; exact h),congrArg Subtype.val eq⟩

theorem index_of_inj {b f : ZFSet.{0}} (ord : Checks.Ord belongs b)
    (inj : Checks.Inj belongs b (r m) f) : ∃ i : Index m, (atIndex i).val.val = b := by
  have size := Existential.size_of_inj inj
  unfold r at size
  rw [card_toZFSet,card_ord] at size
  have ob := ZFSet.isOrdinal_iff_forall_mem_isTransitive.mpr ord
  let B : V m := ⟨b,Height.inside ob.isTransitive size _ (fun _ h => h)⟩
  let y : Ords m := ⟨B,(ordinal_iff _).mpr ob⟩
  exact ⟨ordinalIndex m y,congrArg (fun z : Ords m => z.val.val)
    ((ordinalIndex m).symm_apply_apply y)⟩

end Continuum.FiniteHeight.Prefix
