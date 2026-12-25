import Continuum.LiteralThreshold

/-! # The even domain and the order on it determine the manuscript value -/

noncomputable section
namespace Continuum.Test
open Cardinal Ordinal

def field (r : RealCode) := {x : ℕ | 2*x ∈ r}

def encoded (r : RealCode) (x y : field r) := 2 * Cantor.pair x.val y.val + 1 ∈ r

/-- Check every ordered pair in the real, even when its endpoints
are outside the set on which the order is tested. -/
def Valid (r : RealCode) :=
  (∀ x y, 2 * Cantor.pair x y + 1 ∈ r → x ∈ field r ∧ y ∈ field r) ∧
    IsWellOrder (field r) (encoded r)

variable {r : RealCode} {i : Mu}

theorem Codes.valid (h : Codes r i) : Valid r := by
  obtain ⟨f,d,g⟩ := h
  have t (a b) (l : 2 * Cantor.pair a b + 1 ∈ r) : a ∈ field r ∧ b ∈ field r := by
    obtain ⟨x,y,rfl,rfl,_⟩ := (g a b).mp l
    exact ⟨(d _).mpr ⟨x,rfl⟩,(d _).mpr ⟨y,rfl⟩⟩
  choose e he using fun x : field r => (d x.val).mp x.property
  let m : encoded r ↪r (LT.lt : Domain i → Domain i → Prop) := {
    toFun := e
    inj' := fun x y a => Subtype.ext ((he x).symm.trans ((congrArg f a).trans (he y)))
    map_rel_iff' := by
      intro x y
      change e x < e y ↔ 2 * Cantor.pair x.val y.val + 1 ∈ r
      rw [g]
      constructor
      · exact fun l => ⟨e x,e y,he x,he y,l⟩
      · rintro ⟨a,b,u,v,l⟩
        rwa [f.injective ((he x).trans u.symm),f.injective ((he y).trans v.symm)] }
  exact ⟨t,m.isWellOrder⟩

def Valid.orderType (h : Valid r) : Ordinal.{0} :=
  @Ordinal.type _ (encoded r) h.2

theorem Valid.has_code (h : Valid r) : ∃ i, Codes r i ∧ indexOrd i = h.orderType := by
  let _ := h.2
  have lt : type (encoded r) < typeLT Mu := by
    unfold Mu
    rw [type_toType,Cardinal.lt_ord,card_type]
    exact mk_le_aleph0.trans_lt aleph0_lt_aleph_one
  obtain ⟨i,a⟩ := typein_surj _ lt
  have eq : typeLT (Domain i) = type (encoded r) := (type_toType _).trans a
  obtain ⟨e⟩ := type_eq.mp eq
  refine ⟨i,⟨⟨fun x => (e x).val,fun _ _ l => e.injective (Subtype.ext l)⟩,?_,?_⟩,a⟩
  · intro x
    constructor
    · intro m
      obtain ⟨j,v⟩ := e.surjective ⟨x,m⟩
      exact ⟨j,congrArg Subtype.val v⟩
    · rintro ⟨j,rfl⟩
      exact (e j).property
  · intro x y
    constructor
    · intro l
      obtain ⟨u,v⟩ := h.1 x y l
      obtain ⟨a,ea⟩ := e.surjective ⟨x,u⟩
      obtain ⟨b,eb⟩ := e.surjective ⟨y,v⟩
      refine ⟨a,b,congrArg Subtype.val ea,congrArg Subtype.val eb,e.map_rel_iff.mp ?_⟩
      rw [ea,eb]
      exact l
    · rintro ⟨a,b,rfl,rfl,l⟩
      exact e.map_rel_iff.mpr l

open Classical in
theorem value_eq (r : RealCode) :
    value r = if h : Valid r then h.orderType else 0 := by
  by_cases h : Valid r
  · obtain ⟨i,a,b⟩ := h.has_code
    rw [dite_eq_left h,a.value_eq,b]
  · have no : ¬ ∃ i, Codes r i := fun ⟨_,a⟩ => h a.valid
    rw [dite_eq_right h,value,dite_eq_right no]

end Continuum.Test
end
