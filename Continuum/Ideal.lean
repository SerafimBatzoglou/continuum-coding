module

public import Continuum.Lookup

/-! # The nonstationary ideal is Δ₁ over H with just the parameter K -/

@[expose] public section
namespace Continuum.FiniteHeight.Ideal
open Language Template Cardinal

variable {m : ℕ} (F : Matrix (Params m)) {W : Type 1}

def inputs {A : Type*} (k x : A) : Bool → A
  | false => k
  | true => x

abbrev Slots := Option Bool ⊕ Fin 3

def tag {α : Type} (s : Bool) (d : α) : Matrix α :=
  if s then unitBit d else empty d

def tagged (s : Bool) : Existential Bool :=
  let b : Slots := .inr 0
  let d : Slots := .inr 1
  let w : Slots := .inr 2
  let k : Slots := .inl (some false)
  let x : Slots := .inl (some true)
  let read := (Lookup.formula F).check.rename (Matrix.add (Lookup.params k b x d) w)
  ⟨Matrix.vec none ((tag s d).and read)⟩

def HasTag (s : Bool) (d : V m) : Prop := if s then UnitBit mem d else Empty mem d

theorem tagged_eval (s : Bool) (k x bag : V m) :
    (tagged F s).check.eval mem (Matrix.add (inputs k x) bag) ↔
      ∃ t : Fin 3 → V m, (∀ i, mem (t i) bag) ∧ HasTag s (t 1) ∧
        (Lookup.formula F).check.eval mem (Matrix.add (Lookup.params k (t 0) x (t 1)) (t 2)) := by
  let v := fun t : Fin 3 → V m => Sum.elim (Matrix.add (inputs k x) bag) t
  have eq (t : Fin 3 → V m) :
      v t ∘ Matrix.add (Lookup.params (.inl (some false)) (.inr 0) (.inl (some true))
        (.inr 1)) (.inr 2) = Matrix.add (Lookup.params k (t 0) x (t 1)) (t 2) := by
    funext i
    rcases i with _ | (_|_|_|_) <;> rfl
  unfold v at eq
  cases s <;> simp only [tagged,Matrix.eval_vec,Matrix.eval_and,Matrix.eval_rename,
    tag,HasTag,Bool.false_eq_true,ite_false,ite_true,empty_eval,unit_eval,eq] <;> rfl

theorem tagged_iff (s : Bool) (x : V m) :
    (tagged F s).inClass (inputs (top m) x) ↔ ∃ b d, HasTag s d ∧ G F b x d := by
  constructor
  · rintro ⟨bag,h⟩
    obtain ⟨t,_,e,g⟩ := (tagged_eval F s _ _ _).mp h
    exact ⟨_,_,e,(Lookup.internal F (t 0) x _).mp ⟨_,g⟩⟩
  · rintro ⟨b,d,hd,g⟩
    obtain ⟨w,hw⟩ := (Lookup.internal F b x d).mpr g
    let t : Fin 3 → V m := ![b,d,w]
    obtain ⟨bag,h⟩ := collect t (mk_lt_aleph0.le.trans (aleph0_le_aleph _))
    exact ⟨bag,(tagged_eval F s _ _ _).mpr ⟨t,fun i => (h _).mpr ⟨i,rfl⟩,hd,hw⟩⟩

def NS (x : V m) := Checks.Subset mem x (top m) ∧ ¬ IsStationary (view x)

def yes := tagged F false
def no : Existential Bool :=
  ⟨(Matrix.subset (some true) (some false)).neg.or (tagged F true).check⟩

theorem positive (g : Exact F) (x : V m) : (yes F).inClass (inputs (top m) x) ↔ NS x := by
  rw [yes,tagged_iff]
  constructor
  · rintro ⟨b,d,h,e⟩
    exact ⟨(Classical.choose_spec e).2.1,fun stat =>
      ((g.bit _ _ _ e).mpr ((stationary_iff _).mpr stat)).1 h⟩
  · rintro ⟨hx,ns⟩
    obtain ⟨b,d,e⟩ := g.onto x hx
    exact ⟨b,d,((Classical.choose_spec e).2.2.1).resolve_right
      (fun one => ns ((stationary_iff _).mp ((g.bit _ _ _ e).mp one))),e⟩

theorem negative (g : Exact F) (x : V m) : (no F).inClass (inputs (top m) x) ↔ ¬ NS x := by
  have split : (no F).inClass (inputs (top m) x) ↔ ¬ Checks.Subset mem x (top m) ∨
      (tagged F true).inClass (inputs (top m) x) := by
    constructor
    · rintro ⟨w,h⟩
      unfold no at h
      rw [Matrix.eval_or,Matrix.eval_neg,Matrix.eval_subset] at h
      exact h.imp_right (fun hw => ⟨w,hw⟩)
    · rintro (bad | ⟨w,e⟩)
      · exact ⟨x,(Matrix.eval_or ..).mpr (.inl ((Matrix.eval_neg ..).mpr
          (mt (Matrix.eval_subset ..).mp bad)))⟩
      · exact ⟨w,(Matrix.eval_or ..).mpr (.inr e)⟩
  rw [split,tagged_iff]
  constructor
  · rintro (ns | ⟨b,d,hd,e⟩) h
    · exact ns h.1
    · exact h.2 ((stationary_iff _).mp ((g.bit _ _ _ e).mp hd))
  · intro h
    apply or_iff_not_imp_left.mpr
    intro sub
    obtain ⟨b,d,e⟩ := g.onto x (not_not.mp sub)
    have stat : IsStationary (view x) := by_contra fun ns => h ⟨not_not.mp sub,ns⟩
    exact ⟨b,d,(g.bit _ _ _ e).mpr ((stationary_iff _).mpr stat),e⟩

theorem delta_one (h : (sentence F).holds (mem (m := m))) (x : V m) :
    ((yes F).inClass (inputs (top m) x) ↔ NS x) ∧
    ((no F).inClass (inputs (top m) x) ↔ ¬ NS x) :=
  ⟨positive F ((bound F).mp h).2 x,negative F ((bound F).mp h).2 x⟩

end Continuum.FiniteHeight.Ideal
