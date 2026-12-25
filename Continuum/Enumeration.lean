module

public import Continuum.Bound
public import Continuum.Stationary

/-! # External enumeration by ordinals below λ and the exact stationarity tags -/

@[expose] public section
namespace Continuum.FiniteHeight.Template
open Language Cardinal Ordinal

variable {m : ℕ} (F : Matrix (Params m))

noncomputable def atIndex (b : Index m) := (ordinalIndex m).symm b

theorem value_at (b : Index m) :
    (atIndex b).val.val = (typein (LT.lt : Index m → _ → _) b).toZFSet := by
  have eh := (ordinalIndex m).apply_symm_apply b
  let f := (LT.lt : Index m → _ → Prop)
  have lt : (atIndex b).val.val.rank < Ordinal.type f := by
    change _ < typeLT (base (m+1)).ord.ToType
    rw [type_toType]
    exact size_ord _
  change Ordinal.enum f ⟨_,lt⟩ = b at eh
  have e := typein_enum f lt
  rw [eh] at e
  rw [e]
  exact ((ordinal_iff _).mp (atIndex b).property).toZFSet_rank_eq.symm

noncomputable def asSet (s : Set (Points m)) := (power m).symm s

theorem view_asSet (s : Set (Points m)) : view (asSet s).val = s :=
  (power m).apply_symm_apply s

/-- The enumeration runs over all ordinals below λ. The specification
also asserts the exact graph on all candidate output sets and bits. -/
structure Enumeration where
  values : Index m → Set (Points m)
  tags : Index m → V m
  onto : Function.Surjective values
  graph : ∀ i x d, G F (atIndex i).val x d ↔ x = (asSet (values i)).val ∧ d = tags i
  bit : ∀ i, (tags i).val = {∅} ↔ IsStationary (values i)
  zero : ∀ i, (tags i).val = ∅ ↔ ¬ IsStationary (values i)

theorem enumerate (h : Exact F) : Nonempty (Enumeration F) := by
  choose x d ok using fun i : Index m => h.total _ (atIndex i).property
  let a : Index m → Subsets (top m) := fun i =>
    ⟨x i,(Classical.choose_spec (ok i)).2.1⟩
  let v := (power m) ∘ a
  have xeq (i : Index m) : (asSet (v i)).val = x i :=
    congrArg Subtype.val ((power m).symm_apply_apply (a i))
  have bit (i : Index m) : UnitBit mem (d i) ↔ IsStationary (v i) :=
    (h.bit _ _ _ (ok i)).trans (stationary_iff _)
  refine ⟨⟨v,d,?_,?_,fun i => (unit_iff _).symm.trans (bit i),?_⟩⟩
  · intro s
    obtain ⟨b,e,g⟩ := h.onto _ (asSet s).property
    let B : Ords m := ⟨b,(Classical.choose_spec g).1⟩
    let i := ordinalIndex m B
    have e : (atIndex i).val = b :=
      congrArg Subtype.val ((ordinalIndex m).symm_apply_apply B)
    have eq := (h.single _ _ _ _ _ (ok i) (e.symm ▸ g)).1
    exact ⟨i,(congrArg (power m) (show a i = asSet s from Subtype.ext eq)).trans
      ((power m).apply_symm_apply s)⟩
  · intro i y e
    rw [xeq]
    exact ⟨fun g => h.single _ _ _ _ _ g (ok i),by rintro ⟨rfl,rfl⟩; exact ok i⟩
  · intro i
    rw [← empty_iff,← bit]
    exact ⟨fun he one => one.1 he,fun no =>
      ((Classical.choose_spec (ok i)).2.2.1).resolve_right no⟩

theorem Enumeration.exact {F : Matrix (Params m)} (e : Enumeration F) : Exact F := by
  have all (b : V m) (hb : Checks.Ord mem b) : ∃ i : Index m, (atIndex i).val = b :=
    ⟨ordinalIndex m ⟨b,hb⟩,congrArg Subtype.val ((ordinalIndex m).symm_apply_apply _)⟩
  constructor
  · intro b hb
    obtain ⟨i,rfl⟩ := all b hb
    exact ⟨_,_,(e.graph i _ _).mpr ⟨rfl,rfl⟩⟩
  · intro x hx
    obtain ⟨i,hi⟩ := e.onto (power m ⟨x,hx⟩)
    refine ⟨_,_,(e.graph i _ _).mpr ⟨?_,rfl⟩⟩
    rw [hi]
    exact (congrArg Subtype.val ((power m).symm_apply_apply ⟨x,hx⟩)).symm
  · intro b x d y f gx gy
    obtain ⟨i,rfl⟩ := all b (Classical.choose_spec gx).1
    obtain ⟨ex,ed⟩ := (e.graph _ _ _).mp gx
    obtain ⟨ey,ef⟩ := (e.graph _ _ _).mp gy
    exact ⟨ex.trans ey.symm,ed.trans ef.symm⟩
  · intro b x d g
    obtain ⟨i,rfl⟩ := all b (Classical.choose_spec g).1
    obtain ⟨rfl,rfl⟩ := (e.graph _ _ _).mp g
    rw [unit_iff,stationary_iff,view_asSet,e.bit]

theorem enumeration_iff :
    (sentence F).holds (mem (m := m)) ↔
      base (m+1) ≤ 2 ^ ℵ₀ ∧ Nonempty (Enumeration F) := by
  rw [bound]
  exact and_congr_right fun _ => ⟨enumerate F,fun ⟨e⟩ => e.exact⟩

end Continuum.FiniteHeight.Template
