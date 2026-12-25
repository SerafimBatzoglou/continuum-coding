module

public import Continuum.Delta

/-! # Table readings and the club of agreement of two enumerations -/

@[expose] public section
namespace Continuum
open Cardinal Ordinal Set

abbrev Index (ρ : Cardinal.{0}) := ρ.ord.ToType
abbrev Next (ρ : Cardinal.{0}) := Index (Order.succ ρ)

namespace Index
variable {ρ : Cardinal.{0}}

noncomputable def rank (i : Index ρ) := typein (LT.lt : Index ρ → Index ρ → Prop) i

theorem rank_lt (i : Index ρ) : rank i < ρ.ord := by
  have lt := typein_lt_type (LT.lt : Index ρ → Index ρ → Prop) i
  unfold Index at lt
  rwa [type_toType] at lt

theorem rank_inj : Function.Injective (rank (ρ := ρ)) := typein_injective _

theorem rank_lt_rank {i j : Index ρ} : rank i < rank j ↔ i < j := typein_lt_typein _

theorem rank_card (i : Index ρ) : (rank i).card = #(Iio i) := card_typein i

theorem small (i : Index ρ) : #(Iio i) < ρ :=
  (rank_card i).symm.trans_lt (Cardinal.lt_ord.mp (rank_lt i))

noncomputable def ofOrd (a : Ordinal.{0}) (h : a < ρ.ord) : Index ρ :=
  Ordinal.enum (LT.lt : Index ρ → Index ρ → Prop)
    ⟨a,by change _ < typeLT ρ.ord.ToType; rwa [type_toType]⟩

@[simp] theorem rank_ofOrd {a : Ordinal.{0}} (h : a < ρ.ord) : rank (ofOrd a h) = a :=
  typein_enum _ _

theorem nonempty (h : ℵ₀ ≤ ρ) : Nonempty (Index ρ) :=
  mk_ne_zero_iff.mp (by rw [show #(Index ρ) = ρ from mk_ord_toType _]; exact (aleph0_pos.trans_le h).ne')

end Index

structure RegularHeight (ρ : Cardinal.{0}) : Prop where
  reg : ρ.IsRegular
  unct : ℵ₀ < ρ

namespace RegularHeight
variable {ρ : Cardinal.{0}} (h : RegularHeight ρ)

include h
theorem cof_eq : Order.cof (Index ρ) = ρ := by
  unfold Index
  rw [Ordinal.cof_toType, h.reg.cof_ord]

theorem cof_ne : Order.cof (Index ρ) ≠ ℵ₀ := by rw [h.cof_eq]; exact h.unct.ne'

theorem regular_order : IsRegularCardinalOrder (Index ρ) := by
  constructor
  rw [h.cof_eq]
  exact (type_toType ρ.ord).le

theorem no_max : NoMaxOrder (Index ρ) := by
  let _ := Index.nonempty h.unct.le
  apply (noTopOrder_iff_noMaxOrder _).mp
  rw [← Order.one_lt_cof_iff, h.cof_eq]
  exact one_lt_aleph0.trans h.unct

theorem closed_points (f : Index ρ → Index ρ) :
    IsClub {x | ∀ y < x, f y < x} := by
  let _ := h.regular_order
  let _ := h.no_max
  exact IsClub.diag h.cof_ne (f := fun y => Ioi (f y)) (fun y => isClub_Ioi _)

theorem club_all {J : Type} (small : #J < ρ) {C : J → Set (Index ρ)}
    (c : ∀ j, IsClub (C j)) : IsClub (⋂ j, C j) :=
  IsClub.iInter h.cof_ne (by simpa only [Cardinal.lift_id,h.cof_eq] using small) c

end RegularHeight

abbrev Table (ρ : Cardinal.{0}) := Index ρ → Index ρ → Option Bool

namespace Table
variable {ρ : Cardinal.{0}}

/-- The index range [ρ,ρ⁺). -/
abbrev Address (ρ : Cardinal.{0}) := {b : Next ρ // ρ.ord ≤ Index.rank b}

abbrev Enum (b : Address ρ) := Index ρ ≃ ↥(Iio b.val)

theorem enum_exists (b : Address ρ) : Nonempty (Enum b) := by
  apply Cardinal.eq.mp
  rw [show #(Index ρ) = ρ from mk_ord_toType _]
  exact le_antisymm ((Cardinal.ord_le.mp b.property).trans_eq (Index.rank_card b.val))
    (Order.lt_succ_iff.mp (Index.small b.val))

noncomputable def enumeration (b : Address ρ) : Enum b :=
  Classical.choice (enum_exists b)

variable {b : Address ρ}

noncomputable def initial (e : Enum b) (ξ : Index ρ) : Set (Next ρ) :=
  (fun i => (e i).val) '' Iio ξ

theorem initial_bound (e : Enum b) (ξ : Index ρ) :
    typeLT (initial e ξ) < ρ.ord := by
  rw [Cardinal.lt_ord, card_type]
  exact mk_image_le.trans_lt (Index.small _)

noncomputable def column (e : Enum b) (ξ : Index ρ) : Index ρ :=
  Index.ofOrd _ (initial_bound e ξ)

theorem column_rank (e : Enum b) (ξ : Index ρ) :
    Index.rank (column e ξ) = typeLT (initial e ξ) := Index.rank_ofOrd _

def Read (P : Table ρ) (b : Address ρ) (v : Bool) : Prop :=
  ∃ (e : Enum b) (C : Set (Index ρ)), IsClub C ∧
    ∀ ξ ∈ C, P ξ (column e ξ) = some v

theorem agree (h : RegularHeight ρ) (e f : Enum b) :
    ∃ C : Set (Index ρ), IsClub C ∧ ∀ ξ ∈ C, initial e ξ = initial f ξ := by
  have sub (u v : Enum b) {ξ : Index ρ} (closed : ∀ i < ξ, v.symm (u i) < ξ) :
      initial u ξ ⊆ initial v ξ := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨_, closed i hi, congrArg Subtype.val (v.apply_symm_apply (u i))⟩
  refine ⟨_, IsClub.inter h.cof_ne (h.closed_points (fun i => f.symm (e i)))
    (h.closed_points (fun i => e.symm (f i))), ?_⟩
  exact fun _ hξ => Subset.antisymm (sub e f hξ.1) (sub f e hξ.2)

theorem Read.unique (h : RegularHeight ρ) {P : Table ρ} {v w : Bool}
    (a : Read P b v) (d : Read P b w) : v = w := by
  let _ := Index.nonempty h.unct.le
  obtain ⟨e,C,hc,read⟩ := a
  obtain ⟨f,D,hd,read'⟩ := d
  obtain ⟨E,he,eq⟩ := agree h e f
  obtain ⟨ξ,⟨x,y⟩,z⟩ := (IsClub.inter h.cof_ne (IsClub.inter h.cof_ne hc hd) he).nonempty
  have same : column e ξ = column f ξ := by
    apply Index.rank_inj
    rw [column_rank, column_rank, eq _ z]
  exact Option.some.inj ((read _ x).symm.trans ((congrArg (P ξ) same).trans (read' _ y)))

variable {s : Set (Address ρ)}

/-- Required condition on the last row of a table condition. -/
def Separates (s : Set (Address ρ)) (ξ : Index ρ) : Prop :=
  ∀ b ∈ s, ∀ c ∈ s, b < c →
    initial (enumeration b) ξ ⊆ initial (enumeration c) ξ ∧
    b.val ∈ initial (enumeration c) ξ

theorem Separates.lt {ξ : Index ρ} (h : Separates s ξ) {b c : Address ρ}
    (hb : b ∈ s) (hc : c ∈ s) (lt : b < c) :
    column (enumeration b) ξ < column (enumeration c) ξ := by
  obtain ⟨sub,mem⟩ := h b hb c hc lt
  let B := initial (enumeration b) ξ
  let C := initial (enumeration c) ξ
  let top : C := ⟨b.val, mem⟩
  have lower (x : B) : (⟨x.val, sub x.property⟩ : C) < top := by
    obtain ⟨i, _, eq⟩ := x.property
    change x.val < b.val
    rw [← eq]
    exact (enumeration b i).property
  let f : B → Iio top := fun x => ⟨⟨_,sub x.property⟩,lower x⟩
  let emb : (LT.lt : B → B → Prop) ↪r (LT.lt : Iio top → Iio top → Prop) :=
    RelEmbedding.ofMonotone f fun _ _ he => he
  rw [← Index.rank_lt_rank, column_rank, column_rank]
  exact emb.ordinal_type_le.trans_lt
    (PrincipalSeg.ofElement (LT.lt : C → C → Prop) top).ordinal_type_lt

theorem Separates.injective {ξ : Index ρ} (h : Separates s ξ) :
    Function.Injective (fun b : s => column (enumeration b.val) ξ) := by
  intro b c eq
  rcases lt_trichotomy b.val c.val with lt|same|gt
  · exact ((h.lt b.property c.property lt).ne eq).elim
  · exact Subtype.ext same
  · exact ((h.lt c.property b.property gt).ne eq.symm).elim

theorem separates_club (h : RegularHeight ρ) (small : #s < ρ) :
    ∃ C : Set (Index ρ), IsClub C ∧ ∀ ξ ∈ C, Separates s ξ := by
  let _ := h.no_max
  have pair (x : s × s) : ∃ C : Set (Index ρ), IsClub C ∧
      ∀ ξ ∈ C, x.1.val < x.2.val →
      initial (enumeration x.1.val) ξ ⊆ initial (enumeration x.2.val) ξ ∧
        x.1.val.val ∈ initial (enumeration x.2.val) ξ := by
    rcases x with ⟨⟨b,_⟩,⟨c,_⟩⟩
    by_cases lt : b < c
    · let e := enumeration b
      let f := enumeration c
      let lift (i) : Iio c.val := ⟨(e i).val, lt_trans (show (e i).val < b.val from (e i).property) (show b.val < c.val from lt)⟩
      let top : Iio c.val := ⟨b.val,lt⟩
      refine ⟨_, IsClub.inter h.cof_ne (h.closed_points (fun i => f.symm (lift i)))
        (isClub_Ioi (f.symm top)), ?_⟩
      intro ξ hξ _
      constructor
      · rintro _ ⟨i,hi,rfl⟩
        exact ⟨_, hξ.1 i hi, congrArg Subtype.val (f.apply_symm_apply (lift i))⟩
      · exact ⟨_, hξ.2, congrArg Subtype.val (f.apply_symm_apply top)⟩
    · exact ⟨univ, IsClub.univ, fun _ _ he => (lt he).elim⟩
  choose C club ok using pair
  have sz : #(s × s) < ρ := by
    rw [mk_prod, Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt h.unct.le small small
  refine ⟨_, h.club_all sz club, ?_⟩
  intro ξ hξ b hb c hc lt
  exact ok (⟨b,hb⟩,⟨c,hc⟩) ξ (mem_iInter.mp hξ _) lt

end Table
end Continuum
