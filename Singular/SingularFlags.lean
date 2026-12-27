import SingularMovingResult
/-! Interleave the Boolean filter of the starting order and a Cohen array. -/
noncomputable section
namespace SingularProduct.Moving
open Continuum Cardinal Set Value
variable {κ : Cardinal.{0}} {Q X P : Type} [Preorder Q] [Preorder P]

abbrev Columns (κ : Cardinal.{0}) := Index κ × ℕ

theorem columnSize (inf : ℵ₀ ≤ κ) : #(Columns κ) ≤ κ := by
  simp only [Columns,Index,mk_prod,lift_id,mk_ord_toType,mk_nat]
  exact (mul_le_mul' le_rfl inf).trans_eq (mul_eq_self inf)

abbrev Wiring (κ : Cardinal.{0}) (Q X : Type) := Q ⊕ X ↪ Index κ

omit [Preorder Q] in
theorem wire (inf : ℵ₀ ≤ κ) (q : #Q ≤ κ) (x : #X ≤ κ) :
    Nonempty (Wiring κ Q X) := by
  apply (Cardinal.le_def _ _).mp
  simp only [mk_sum,Index,lift_id,mk_ord_toType]
  exact (add_le_add q x).trans_eq (Cardinal.add_eq_self inf)

def first : Projection (Q × Cohen X Bool) Q where
  proj := Prod.fst
  mono := fun _ _ h => h.1
  lift p x h := ⟨(x,p.2),⟨h,le_rfl⟩,le_rfl⟩

def old (v : Q ⊕ X) : Value (Q × Cohen X Bool) := match v with
  | .inl q => BooleanTest.pull first (cone q)
  | .inr x => close fun p => p.2.val x = some true

def select (e : Wiring κ Q X) : Selector κ Q X :=
  Function.extend e old (fun _ => ⊥)
theorem wired (e : Wiring κ Q X) (v : Q ⊕ X) : select e (e v) = old v :=
  e.injective.extend_apply _ _ _

theorem cohenDown {p q : Q × Cohen X Bool} {x : X} {b : Bool}
    (l : q ≤ p) (d : p.2.val x = some b) : q.2.val x = some b :=
  (l.2 _ (show p.2.val x ≠ none by simp [d])).trans d

theorem cohenSigned {x : X} {b : Bool} {p : Q × Cohen X Bool}
    (d : p.2.val x = some b) : (signed (old (.inr x)) b).atCond p := by
  cases b
  · intro q l a
    obtain ⟨t,u,e⟩ := a q le_rfl
    exact Bool.false_ne_true (Option.some.inj ((cohenDown (u.trans l) d).symm.trans e))
  · exact fun q l => ⟨q,le_rfl,cohenDown l d⟩

theorem readCohen {x : X} {b : Bool} {p : Q × Cohen X Bool}
    (d : (signed (old (.inr x)) b).atCond p) : p.2.val x = some b := by
  cases e : p.2.val x with
  | none =>
    obtain ⟨t,u,r,_⟩ := Cohen.assign p.2 x (!b) (fun m => m e)
    have bad := sameSign ((signed _ _).down (show (p.1,t) ≤ p from ⟨le_rfl,u⟩) d)
      (cohenSigned r)
    cases b <;> contradiction
  | some v => exact congrArg some (sameSign (cohenSigned e) d)

def Sep (Q : Type) [Preorder Q] := ∀ p q : Q, (cone q).atCond p → p ≤ q
theorem coneAt (s : Sep Q) (p q : Q) : (cone q).atCond p ↔ p ≤ q :=
  ⟨s _ _,fun l t u => ⟨t,le_rfl,u.trans l⟩⟩

abbrev Base (P : Type) [Preorder P] := ↥(Set.range (cone (P := P)))
theorem baseSmall (P : Type) [Preorder P] : #(Base P) ≤ #P := mk_range_le

theorem separated (P : Type) [Preorder P] : Sep (Base P) := by
  rintro ⟨_,p,rfl⟩ ⟨_,q,rfl⟩ h
  change cone p ≤ cone q
  apply le_cone.mpr
  intro v l
  have a : cone v ≤ cone p := le_cone.mpr (fun t u => ⟨t,le_rfl,u.trans l⟩)
  obtain ⟨⟨_,r,rfl⟩,b,c⟩ := h ⟨_,v,rfl⟩ a
  have m : (cone v).atCond r := le_cone.mp b
  have k : (cone q).atCond r := le_cone.mp c
  obtain ⟨s,d,e⟩ := m r le_rfl
  obtain ⟨t,u,g⟩ := k s d
  exact ⟨t,u.trans e,g⟩

def baseProjection (P : Type) [Preorder P] : Projection P (Base P) where
  proj p := ⟨_,p,rfl⟩
  mono := fun _ _ l => show cone _ ≤ cone _ from le_cone.mpr (fun r k => ⟨r,le_rfl,k.trans l⟩)
  lift := by
    rintro p ⟨_,q,rfl⟩ l
    have h : (cone p).atCond q := le_cone.mp l
    obtain ⟨r,d,e⟩ := h q le_rfl
    exact ⟨r,e,show cone r ≤ cone q from le_cone.mpr (fun t u => ⟨t,le_rfl,u.trans d⟩)⟩

theorem baseValues (x : Value P) :
    ∃ y : Value (Base P), BooleanTest.pull (baseProjection P) y = x := by
  let y : Value (Base P) := close (fun q => q.val ≤ x)
  refine ⟨y,Value.ext fun p => ?_⟩
  constructor
  · intro h
    apply x.regular
    intro q l
    obtain ⟨⟨_,r,rfl⟩,d,e⟩ := h _ ((baseProjection P).mono l)
    have z : (cone q).atCond r := le_cone.mp d
    obtain ⟨t,u,v⟩ := z r le_rfl
    exact ⟨t,v,x.down u (le_cone.mp e)⟩
  exact fun d q l => ⟨q,le_rfl,(show q.val ≤ cone p from l).trans (le_cone.mpr d)⟩

end SingularProduct.Moving
end
