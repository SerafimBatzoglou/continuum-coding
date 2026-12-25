module

public import Continuum.Good

/-! # Defining comparison by a segment which separates two objects -/

@[expose] public section
namespace Continuum.FiniteHeight.Catalog
open Language Template Cardinal

universe u
variable {m : ℕ} {X : Type u} (C : Catalog m X)

theorem exists_segment (y : X) : ∃ A, C.Represents A {x | C.before x y} := by
  let i := C.first y
  let J := {j : Index m // j < i}
  let f := fun j : J => (C.encode (C.atPos j.val)).val
  refine ⟨ZFSet.range f, fun z => ?_⟩
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨C.atPos j.val,lt_of_le_of_lt (C.earliest j.val) j.property,rfl⟩
  · rintro ⟨x,h,rfl⟩
    exact ⟨⟨C.first x,h⟩,by simp [f,C.hit]⟩

theorem segment_internal (a : V m) :
    (Prefix.formula C.formula).inClass (Ideal.inputs (top m) a) ↔ C.Segment a.val := by
  constructor
  · intro h
    have e : Subtype.val ∘ Ideal.inputs (top m) a = Ideal.inputs (r m) a.val := by
      funext i
      cases i <;> rfl
    apply C.prefix_sound
    exact e ▸ (Prefix.formula C.formula).upward (closed m) _ h
  · intro h
    obtain ⟨b,e,g⟩ := C.prefix_complete _ h
    rwa [Subtype.ext e] at g

theorem separates (x y : X) :
    C.before x y ↔ ∃ a : V m, C.Segment a.val ∧ mem (C.encode x) a ∧ ¬ mem (C.encode y) a := by
  constructor
  · intro lt
    obtain ⟨A,hA⟩ := C.exists_segment y
    obtain ⟨a,rfl,g⟩ := C.prefix_complete A ⟨y,hA⟩
    refine ⟨a,⟨y,hA⟩,(hA _).mpr ⟨x,lt,rfl⟩,fun hy => ?_⟩
    obtain ⟨u,h,e⟩ := (hA _).mp hy
    obtain rfl := C.encode.injective (Subtype.ext e)
    exact lt_irrefl (C.first u) h
  · rintro ⟨a,⟨z,hz⟩,hx,hy⟩
    obtain ⟨u,h,e⟩ := (hz _).mp hx
    obtain rfl := C.encode.injective (Subtype.ext e)
    exact lt_of_lt_of_le h (le_of_not_gt (fun he => hy ((hz _).mpr ⟨y,he,rfl⟩)))

abbrev CompSlots := Option Entry ⊕ Fin 2

/-- The entry slots k, b, x now hold the parameter and the two objects. -/
def splitTest (p : Existential Entry) : Existential Entry :=
  let k : CompSlots := .inl (some .k)
  let x : CompSlots := .inl (some .b)
  let y : CompSlots := .inl (some .x)
  let a : CompSlots := .inr 0
  let w : CompSlots := .inr 1
  let cert := (Prefix.formula p).check.rename (Matrix.add (Ideal.inputs k a) w)
  ⟨Matrix.vec none (cert.and ((Matrix.mem x a).and (Matrix.mem y a).neg))⟩

theorem split_eval (k x y bag : V m) :
    (splitTest C.formula).check.eval mem (Matrix.add (entry k x y) bag) ↔
      ∃ t : Fin 2 → V m, (∀ j, mem (t j) bag) ∧
        (Prefix.formula C.formula).check.eval mem (Matrix.add (Ideal.inputs k (t 0)) (t 1)) ∧
        mem x (t 0) ∧ ¬ mem y (t 0) := by
  have eq (t : Fin 2 → V m) : Sum.elim (Matrix.add (entry k x y) bag) t ∘
      Matrix.add (Ideal.inputs (.inl (some .k)) (.inr 0)) (.inr 1) =
        Matrix.add (Ideal.inputs k (t 0)) (t 1) := by
    funext i
    rcases i with _|(_|_) <;> rfl
  simp only [splitTest,Matrix.eval_vec,Matrix.eval_and,Matrix.eval_rename,eq,Matrix.eval_mem,
    Matrix.eval_neg,Matrix.add_none]
  rfl

theorem split_iff (x y : X) :
    (splitTest C.formula).inClass (entry (top m) (C.encode x) (C.encode y)) ↔ C.before x y := by
  rw [C.separates]
  constructor
  · rintro ⟨bag,h⟩
    obtain ⟨t,_,hw,hx,hy⟩ := (C.split_eval _ _ _ _).mp h
    exact ⟨t 0,(C.segment_internal _).mp ⟨t 1,hw⟩,hx,hy⟩
  · rintro ⟨a,ha,hx,hy⟩
    obtain ⟨w,hw⟩ := (C.segment_internal a).mpr ha
    let t : Fin 2 → V m := ![a,w]
    obtain ⟨bag,h⟩ := collect t (mk_lt_aleph0.le.trans (aleph0_le_aleph _))
    exact ⟨bag,(C.split_eval _ _ _ _).mpr ⟨t,fun i => (h _).mpr ⟨i,rfl⟩,hw,hx,hy⟩⟩


def guard (full : Bool) : Matrix Entry :=
  if full then .eq .k .k else (Matrix.subset .b .k).and (Matrix.subset .x .k)

def scope (full : Bool) (x y : V m) : Prop :=
  if full then True else Checks.Subset mem x (top m) ∧ Checks.Subset mem y (top m)

def positive (full : Bool) (p : Existential Entry) : Existential Entry :=
  ⟨((guard full).rename some).and (splitTest p).check⟩

def swap : Entry → Entry
  | .k => .k
  | .b => .x
  | .x => .b

def negative (full : Bool) (p : Existential Entry) : Existential Entry :=
  ⟨((guard full).neg.or (Matrix.eq .b .x) |>.rename some).or
    ((splitTest p).rename swap).check⟩

theorem guard_iff (full : Bool) (x y : V m) (w : V m) :
    ((guard full).rename some).eval mem (Matrix.add (entry (top m) x y) w) ↔
      scope full x y := by
  cases full <;> simp [guard,scope,entry,Function.comp_def]

theorem pos_iff (full : Bool) (x y : V m) :
    (positive full C.formula).inClass (entry (top m) x y) ↔
      scope full x y ∧ (splitTest C.formula).inClass (entry (top m) x y) := by
  change (∃ w, (positive full C.formula).check.eval mem (Matrix.add (entry (top m) x y) w)) ↔ _
  simp only [positive, Matrix.eval_and, guard_iff, exists_and_left]
  rfl

theorem neg_iff (full : Bool) (x y : V m) :
    (negative full C.formula).inClass (entry (top m) x y) ↔
      (¬ scope full x y ∨ x = y) ∨ (splitTest C.formula).inClass (entry (top m) y x) := by
  have e (w : V m) : Matrix.add (entry (top m) x y) w ∘ Option.map swap =
      Matrix.add (entry (top m) y x) w := by
    funext i
    rcases i with _|(_|_|_) <;> rfl
  have h (w : V m) :
      (negative full C.formula).check.eval mem (Matrix.add (entry (top m) x y) w) ↔
      (¬ scope full x y ∨ x = y) ∨ (splitTest C.formula).check.eval mem
        (Matrix.add (entry (top m) y x) w) := by
    have g := guard_iff full x y w
    rw [Matrix.eval_rename] at g
    simp only [negative,Matrix.eval_or,Matrix.eval_rename,Matrix.eval_eq,Matrix.eval_neg,
      Existential.rename,e,g]
    rfl
  constructor
  · rintro ⟨w,hw⟩
    exact ((h w).mp hw).imp_right fun a => ⟨w,a⟩
  · rintro (ok|⟨w,t⟩)
    · exact ⟨x,(h x).mpr (.inl ok)⟩
    · exact ⟨w,(h w).mpr (.inr t)⟩

def Compares (x y : V m) := ∃ a b, C.encode a = x ∧ C.encode b = y ∧ C.before a b

theorem delta (full : Bool)
    (range : ∀ x y : V m, scope full x y ↔ (∃ a, C.encode a = x) ∧ (∃ b, C.encode b = y))
    (x y : V m) :
    ((positive full C.formula).inClass (entry (top m) x y) ↔ C.Compares x y) ∧
    ((negative full C.formula).inClass (entry (top m) x y) ↔ ¬ C.Compares x y) := by
  rw [C.pos_iff,C.neg_iff]
  by_cases both : scope full x y
  · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := (range x y).mp both
    have comp : C.Compares (C.encode a) (C.encode b) ↔ C.before a b := by
      refine ⟨?_,fun h => ⟨a,b,rfl,rfl,h⟩⟩
      rintro ⟨u,v,h,k,l⟩
      rwa [C.encode.injective h,C.encode.injective k] at l
    rw [C.split_iff,C.split_iff,comp]
    simp only [both,true_and,not_true,false_or,C.encode.injective.eq_iff]
    change (a = b ∨ C.first b < C.first a ↔ ¬ C.first a < C.first b)
    rw [not_lt,le_iff_eq_or_lt,C.first_inj.eq_iff,eq_comm (a := b)]
  · have no : ¬ C.Compares x y := by
      rintro ⟨a,b,h,k,_⟩
      exact both ((range x y).mpr ⟨⟨a,h⟩,⟨b,k⟩⟩)
    simp [both,no]

end Continuum.FiniteHeight.Catalog
