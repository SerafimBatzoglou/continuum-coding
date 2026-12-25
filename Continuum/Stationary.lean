module

public import Continuum.Template
public import Continuum.ClubSyntax

/-! # Identifying the club and stationarity tests with the ambient predicates -/

@[expose] public section
namespace Continuum.FiniteHeight
open Cardinal Ordinal Language

abbrev Points (m : ℕ) := (base m).ord.ToType

variable {m : ℕ}

noncomputable def point (i : Points m) : V m :=
  ord (typein (LT.lt : Points m → _ → _) i) (lt_ord.mp (typein_lt_self i)).le

theorem point_lt (i j : Points m) : mem (point i) (point j) ↔ i < j :=
  mem_ord.trans (typein_lt_typein _)

theorem point_top (i : Points m) : mem (point i) (top m) :=
  toZFSet_mem_toZFSet_iff.mpr (typein_lt_self i)

theorem point_inj : Function.Injective (point (m := m)) := by
  intro i j e
  exact typein_injective (LT.lt : Points m → _ → _)
    (toZFSet_injective (congrArg Subtype.val e))

theorem in_top {x : V m} (h : mem x (top m)) : ∃ i : Points m, point i = x := by
  obtain ⟨a,lt,e⟩ := mem_toZFSet_iff.mp (show x.val ∈ (base m).ord.toZFSet from h)
  have small : a < typeLT (Points m) := by rw [type_toType]; exact lt
  obtain ⟨i,r⟩ := typein_surj (LT.lt : Points m → _ → _) small
  exact ⟨i,Subtype.ext ((congrArg Ordinal.toZFSet r).trans e)⟩

theorem in_point {x : V m} {i : Points m} (h : mem x (point i)) :
    ∃ j : Points m, j < i ∧ point j = x := by
  have hx : mem x (top m) := (ZFSet.isOrdinal_toZFSet _).isTransitive.mem_trans h (point_top i)
  obtain ⟨j,rfl⟩ := in_top hx
  exact ⟨j,(point_lt _ _).mp h,rfl⟩

def view (x : V m) : Set (Points m) := {i | mem (point i) x}

noncomputable def power (m : ℕ) : Subsets (top m) ≃ Set (Points m) := by
  apply Equiv.ofBijective (fun x => view x.val)
  constructor
  · intro x y h
    apply Subtype.ext
    apply ext
    intro z
    by_cases hz : mem z (top m)
    · obtain ⟨i,rfl⟩ := in_top hz
      exact Set.ext_iff.mp h i
    · exact iff_of_false (mt (x.property z) hz) (mt (y.property z) hz)
  · intro s
    obtain ⟨x,hx⟩ := collect (fun i : s => point i.val)
      ((mk_subtype_le _).trans (mk_ord_toType (base m)).le)
    have sub : Checks.Subset mem x (top m) := by
      intro z hz
      obtain ⟨i,rfl⟩ := (hx _).mp hz
      exact point_top _
    refine ⟨⟨x,sub⟩,Set.ext fun i => (hx (point i)).trans ?_⟩
    constructor
    · rintro ⟨j,e⟩
      exact point_inj e ▸ j.property
    · exact fun hi => ⟨⟨i,hi⟩,rfl⟩

theorem club_iff (c : V m) :
    Club mem c (top m) ↔ Checks.Subset mem c (top m) ∧ IsClub (view c) := by
  rw [Language.club_iff, Club]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨unb,closed⟩
    constructor
    · intro i
      obtain ⟨y,hy,ne,hit⟩ := unb _ (point_top i)
      obtain ⟨j,rfl⟩ := in_top hy
      exact ⟨j,mt (point_lt j i).mpr ne,hit⟩
    · rintro i ⟨⟨j,lt,hit⟩,app⟩
      refine closed _ (point_top i) ⟨⟨_,(point_lt _ _).mpr lt,hit⟩,?_⟩
      intro x hx
      obtain ⟨j,l,rfl⟩ := in_point hx
      obtain ⟨k,lj,li,g⟩ := app j l
      exact ⟨_,(point_lt _ _).mpr li,(point_lt _ _).mpr lj,g⟩
  · rintro ⟨unb,closed⟩
    constructor
    · intro x hx
      obtain ⟨i,rfl⟩ := in_top hx
      obtain ⟨j,l,hj⟩ := unb i
      exact ⟨_,point_top j,mt (point_lt j i).mp l,hj⟩
    · rintro x hx ⟨⟨y,hy,hit⟩,app⟩
      obtain ⟨i,rfl⟩ := in_top hx
      obtain ⟨j,l,rfl⟩ := in_point hy
      refine closed i ⟨⟨j,l,hit⟩,?_⟩
      intro k lt
      obtain ⟨z,hz,lt,g⟩ := app _ ((point_lt _ _).mpr lt)
      obtain ⟨n,ln,rfl⟩ := in_point hz
      exact ⟨n,(point_lt _ _).mp lt,ln,g⟩

theorem stationary_iff (x : V m) :
    Stationary mem (top m) x ↔ IsStationary (view x) := by
  constructor
  · intro h s hs
    let c := (power m).symm s
    have e : view c.val = s := (power m).apply_symm_apply _
    obtain ⟨z,hx,hz⟩ := h c.val ((club_iff _).mpr ⟨c.property,e.symm ▸ hs⟩)
    obtain ⟨i,rfl⟩ := in_top (c.property _ hz)
    exact ⟨i,hx,e ▸ (show i ∈ view c.val from hz)⟩
  · intro h c hc
    obtain ⟨i,hx,hc⟩ := h ((club_iff _).mp hc).2
    exact ⟨point i,hx,hc⟩

end Continuum.FiniteHeight
