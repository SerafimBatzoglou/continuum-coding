module

public import Continuum.HeightRelation

/-! # The order type of a small represented well-order -/

@[expose] public section
namespace Continuum.FiniteHeight
open Language Cardinal Ordinal
variable {height : ℕ}

namespace Segment
variable {X : Type}

noncomputable def ofMap (f : X → V height) (inj : Function.Injective f) (small : #X ≤ base height) :
    Segment height X :=
  ⟨⟨f,inj,small⟩,(collect f small).choose,(collect f small).choose_spec⟩

theorem bound_eq (A B : Segment height X) (eq : ∀ x, A.val x = B.val x) : A.bound = B.bound := by
  apply FiniteHeight.ext
  intro z
  rw [A.member,B.member]
  exact exists_congr fun x => by rw [eq]

theorem pos_lt (o : Ordinal.{0}) (x : o.ToType) :
    typein (LT.lt : o.ToType → _ → Prop) x < o := by
  have h := typein_lt_type (LT.lt : o.ToType → _ → Prop) x
  rwa [type_toType] at h

noncomputable def standard (o : Ordinal.{0}) (h : o.card ≤ base height) : Segment height o.ToType where
  val x := ord _ ((Ordinal.card_le_card (pos_lt o x).le).trans h)
  inj := fun _ _ e => typein_injective _ (toZFSet_injective (congrArg Subtype.val e))
  small := (mk_toType _).le.trans h
  bound := ord o h
  member x := by
    constructor
    · intro hx
      obtain ⟨a,lt,rfl⟩ := member_ord hx
      have ha : a < typeLT o.ToType := lt.trans_eq (type_toType _).symm
      obtain ⟨i,rfl⟩ := typein_surj _ ha
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      rw [mem_ord]
      exact pos_lt o i

theorem standard_mem (o : Ordinal.{0}) (h : o.card ≤ base height) (i j : o.ToType) :
    mem ((standard o h).val i) ((standard o h).val j) ↔ i < j := by
  simp only [standard,mem_ord,typein_lt_typein]

end Segment

namespace BRel
variable (R : BRel height)

def TypeOf (A y : V height) : Prop :=
  Checks.Ord mem y ∧ ∃ f, Checks.Bij f A y ∧
    ∀ x, mem x A → ∀ z, mem z A → (R.rel x z ↔ Checks.ImageLt f y x z)

def typeCheck {Γ : Type 1} {C : Context height Γ} {a y : Γ → V height} (A : C.Ref a) (Y : C.Ref y) :
    C.Code (fun γ => R.TypeOf (a γ) (y γ)) := by
  let f := C.last id
  let B := C.bind id
  let x := (B.last id).up id
  let z := (B.bind id).last id
  let o := ((f.up id).up id).imageLt (((Y.up id).up id).up id) x z
  let p := (A.up id).ball (((A.up id).up id).ball ((R.check x z).iff o))
  exact Y.ord.code.and (Context.any ((f.bij (A.up id) (Y.up id)).and p).code)

variable {X : Type} (A : Segment height X) (r : X → X → Prop) [IsWellOrder X r]

theorem typeOf_ord (ok : ∀ x y, R.rel (A.val x) (A.val y) ↔ r x y)
    (o : Ordinal.{0}) (h) :
    R.TypeOf A.bound (ord o h) ↔ type r = o := by
  let B := Segment.standard o h
  have iso : type r = o ↔ Nonempty (r ≃r (LT.lt : o.ToType → _ → Prop)) := by
    rw [← type_eq]
    change _ ↔ type r = typeLT o.ToType
    rw [type_toType]
  rw [iso]
  constructor
  · rintro ⟨_,f,bj,p⟩
    obtain ⟨e,g⟩ := (A.bij_iff B f).mp bj
    refine ⟨⟨e,?_⟩⟩
    intro x y
    exact (((ok x y).symm.trans (p _ (A.inside x) _ (A.inside y))).trans
      ((g.imageLt x y).trans (Segment.standard_mem o h _ _))).symm
  · rintro ⟨e⟩
    obtain ⟨f,g⟩ := A.graph_exists B e.toEquiv
    refine ⟨ord_valid,f,(A.bij_iff B _).mpr ⟨_,g⟩,?_⟩
    intro x hx y hy
    obtain ⟨u,rfl⟩ := (A.member _).mp hx
    obtain ⟨v,rfl⟩ := (A.member _).mp hy
    exact ((ok _ _).trans e.map_rel_iff.symm).trans
      ((g.imageLt u v).trans (Segment.standard_mem o h _ _)).symm

theorem typeOf_iff (ok : ∀ x y, R.rel (A.val x) (A.val y) ↔ r x y)
    {o : Ordinal.{0}} (eq : type r = o) {h : o.card ≤ base height} (y : V height) :
    R.TypeOf A.bound y ↔ y = ord o h := by
  constructor
  · intro t
    obtain ⟨a,s,rfl⟩ := ordinal_rep t.1
    exact Subtype.ext (congrArg toZFSet (((R.typeOf_ord A r ok a s).mp t).symm.trans eq))
  · rintro rfl
    exact (R.typeOf_ord A r ok o h).mpr eq

end BRel
end Continuum.FiniteHeight
