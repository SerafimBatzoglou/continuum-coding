module

public import Continuum.Prefix

/-!
# Goodness in V, including rejection of all spurious sets

One formula in the membership language, with K and the candidate set in
its only two slots. In particular the initial segment is not a parameter
naming the enumeration.
-/

@[expose] public section
namespace Continuum.FiniteHeight.Catalog
open Language Template Cardinal

universe u
variable {m : ℕ} {X : Type u} (C : Catalog m X)

def Represents (A : ZFSet.{0}) (s : Set X) :=
  ∀ z : ZFSet.{0}, z ∈ A ↔ ∃ x ∈ s, (C.encode x).val = z

def Segment (A : ZFSet.{0}) := ∃ y, C.Represents A {x | C.before x y}

theorem prefix_iff (A : ZFSet.{0}) :
    C.Segment A ↔ ∃ i, C.Represents A (C.initial i) := by
  constructor
  · rintro ⟨y,h⟩
    have e : C.initial (C.first y) = {x | C.before x y} :=
      Set.ext fun x => C.mem_initial _ _
    exact ⟨_,e.symm ▸ h⟩
  · rintro ⟨i,h⟩
    obtain ⟨y,e⟩ := C.proper i
    exact ⟨y,e ▸ h⟩

theorem prefix_sound (A : ZFSet.{0})
    (h : (Prefix.formula C.formula).inV (Ideal.inputs (r m) A)) : C.Segment A := by
  obtain ⟨bag,h⟩ := h
  obtain ⟨b,_,f,_,ord,inj,dom,ran⟩ := (Prefix.formula_eval C.formula belongs _ _ _).mp h
  obtain ⟨i,rfl⟩ := Prefix.index_of_inj ord inj
  apply (C.prefix_iff A).mpr
  refine ⟨i,fun z => ?_⟩
  constructor
  · intro hz
    obtain ⟨j,lt,w,_,hw⟩ := ran z hz
    obtain ⟨k,rfl,hk⟩ := C.ambient j z ⟨w,hw⟩
    exact ⟨C.atPos k,⟨k,(Prefix.below _ _).mp lt,rfl⟩,hk⟩
  · rintro ⟨_,⟨j,lt,rfl⟩,rfl⟩
    obtain ⟨y,hy,w,_,hw⟩ := dom _ ((Prefix.below _ _).mpr lt)
    obtain ⟨k,eq,rfl⟩ := C.ambient _ y ⟨w,hw⟩
    have e : k = j := (ordinalIndex m).symm.injective (Subtype.ext (Subtype.ext eq))
    rwa [← e]

theorem prefix_complete (A : ZFSet.{0}) (h : C.Segment A) :
    ∃ a : V m, a.val = A ∧ (Prefix.formula C.formula).inClass (Ideal.inputs (top m) a) := by
  obtain ⟨i,hi⟩ := (C.prefix_iff _).mp h
  let b := (atIndex i).val
  let J := {j : Index m // j < i}
  have size : #J ≤ base m := by
    change #({j : Index m // j < i}) ≤ base m
    rw [← Ordinal.card_typein (r := (LT.lt : Index m → _ → _))]
    exact Order.lt_succ_iff.mp (lt_of_lt_of_eq (lt_ord.mp (Ordinal.typein_lt_self i)) (succ m).symm)
  let x := fun j : J => C.encode (C.atPos j.val)
  obtain ⟨a,ha⟩ := collect x size
  have eq : a.val = A := by
    apply ZFSet.ext
    intro z
    rw [hi]
    constructor
    · intro hz
      obtain ⟨j,hj⟩ := (ha ⟨z,a.property.mem hz⟩).mp hz
      exact ⟨_,⟨j.val,j.property,rfl⟩,congrArg Subtype.val hj⟩
    · rintro ⟨_,⟨j,lt,rfl⟩,rfl⟩
      exact (ha _).mpr ⟨⟨j,lt⟩,rfl⟩
  obtain ⟨f,hf⟩ := (inj_iff b (top m)).mpr (by rw [top_card]; exact small _)
  choose w hw using fun j : J => C.internal j.val
  let vals : Fin 2 ⊕ J → V m := Sum.elim ![b,f] w
  have fits : #(Fin 2 ⊕ J) ≤ base m := by
    rw [mk_sum,lift_id,lift_id]
    exact (add_le_add ((mk_lt_aleph0 (α := Fin 2)).le.trans (aleph0_le_aleph _)) size).trans_eq
      (Cardinal.add_eq_self (aleph0_le_aleph _))
  obtain ⟨bag,hbag⟩ := collect vals fits
  have row (j : J) : Prefix.Row C.formula mem (top m) bag (atIndex j.val).val (x j) :=
    ⟨_,(hbag _).mpr ⟨.inr j,rfl⟩,hw j⟩
  refine ⟨a,eq,bag,(Prefix.formula_eval C.formula mem _ _ _).mpr
    ⟨b,(hbag _).mpr ⟨.inl 0,rfl⟩,f,(hbag _).mpr ⟨.inl 1,rfl⟩,(atIndex i).property,hf,?_,?_⟩⟩
  · intro y hy
    obtain ⟨j,lt,e⟩ := Prefix.all_below (i := i) (b := y.val) hy
    have eq : (atIndex j).val = y := Subtype.ext e
    rw [← eq]
    exact ⟨x ⟨j,lt⟩,(ha _).mpr ⟨_,rfl⟩,row ⟨j,lt⟩⟩
  · intro y hy
    obtain ⟨j,rfl⟩ := (ha y).mp hy
    exact ⟨_,(Prefix.below _ _).mpr j.property,row j⟩

theorem good (A : ZFSet.{0}) :
    (Prefix.formula C.formula).inV (Ideal.inputs (r m) A) ↔ C.Segment A := by
  refine ⟨C.prefix_sound A,fun h => ?_⟩
  obtain ⟨a,rfl,ok⟩ := C.prefix_complete A h
  have eq : Subtype.val ∘ Ideal.inputs (top m) a = Ideal.inputs (r m) a.val := by
    funext t
    cases t <;> rfl
  exact eq ▸ (Prefix.formula C.formula).upward (closed m) _ ok

end Continuum.FiniteHeight.Catalog
