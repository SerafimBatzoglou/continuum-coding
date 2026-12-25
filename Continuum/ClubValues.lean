import Continuum.BitValues

/-! # Unboundedness, closure and meeting in the actual stationarity clauses -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open Language.Matrix (add)

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α : Type} {p q : P} {m : ℕ}
open Iteration.Final Tower.Full
variable {n : ℕ}

open Set SmallName.Compiled StationaryName
variable {o : Ordinal.{0}}

def initial (i : o.ToType) (j : Iio i) : i.toOrd.val.ToType :=
  Ordinal.ToType.mk ⟨j.val.toOrd.val,j.property⟩

theorem onto_initial (i : o.ToType) : Function.Surjective (initial i) := by
  intro j
  let k : o.ToType := Ordinal.ToType.mk ⟨j.toOrd.val,lt_trans (show j.toOrd.val < i.toOrd.val from j.toOrd.property) (show i.toOrd.val < o from i.toOrd.property)⟩
  have ki : k < i := by
    change k.toOrd.val < i.toOrd.val
    simpa only [k,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply] using (show j.toOrd.val < i.toOrd.val from j.toOrd.property)
  refine ⟨⟨k,ki⟩,Ordinal.ToType.mk.symm.injective (Subtype.ext ?_)⟩
  simp only [initial,k,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply]

theorem ball_cut (i : o.ToType) (v : α → Obj P) (a : α) (f : Language.Matrix (Option α))
    (e : v a = below P o i) :
    truth (.all a f) v = ⨅ j : Iio i, truth f (add v (below P o j.val)) := by
  rw [truth_all_family _ _ _ _ (e.trans (ground_eq ..)),← (onto_initial i).iInf_comp]
  simp only [initial,below,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply]

theorem bex_cut (i : o.ToType) (v : α → Obj P) (a : α) (f : Language.Matrix (Option α))
    (e : v a = below P o i) :
    truth (Language.Matrix.ex a f) v = ⨆ j : Iio i, truth f (add v (below P o j.val)) := by
  rw [truth_ex _ _ _ _ (e.trans (ground_eq ..)),← (onto_initial i).iSup_comp]
  simp only [initial,below,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply]

omit [Nonempty P] in
theorem unbounded (c : Points m → Value P) (i : Points m) :
    (⨆ j : Points m, Value.const P (¬ j < i) ⊓ c j) = ⨆ j : Ici i, c j.val := by
  apply Value.ext
  intro p
  rw [some_at,some_at]
  constructor
  · intro h q d
    obtain ⟨r,k,j,b,u⟩ := h q d
    exact ⟨r,k,⟨j,le_of_not_gt b⟩,u⟩
  · intro h q d
    obtain ⟨r,k,j,u⟩ := h q d
    exact ⟨r,k,j.val,not_lt_of_ge j.property,u⟩

omit [Nonempty P] in
theorem approximate (c : Points m → Value P) (i : Points m) :
    (⨅ j : Iio i, ⨆ k : Iio i, Value.const P (j.val < k.val) ⊓ c k.val) =
      ⨅ j, ⨅ _ : j < i, ⨆ k : Ioo j i, c k.val := by
  apply Value.ext
  intro p
  simp only [all_at,some_at]
  constructor
  · intro h j l q d
    obtain ⟨r,t,k,a,b⟩ := h ⟨j,l⟩ q d
    exact ⟨r,t,⟨k.val,a,k.property⟩,b⟩
  · intro h j q d
    obtain ⟨r,t,k,b⟩ := h j.val j.property q d
    exact ⟨r,t,⟨k.val,k.property.2⟩,k.property.1,b⟩

theorem club_truth (v : α → Obj P) (c k : α) (h : v k = topSet P m) :
    truth (FiniteHeight.club c k) v =
      v c ⊆ᴮ topSet P m ⊓ Tower.Full.club ((points P m).trace (v c)) := by
  let o := (base m).ord
  have e : v k = family (below P o) := h.trans (ground_eq ..)
  rw [FiniteHeight.club,t_and,truth_sub,h,t_and,truth_all_family _ _ _ _ e,
    truth_all_family _ _ _ _ e]
  congr 1
  change _ = Tower.Full.club (fun i => below P o i ∈ᴮ v c)
  rw [Tower.Full.club]
  congr 1
  · apply iInf_congr
    intro i
    rw [truth_ex _ _ _ _ (show add v _ (some k) = _ from e)]
    simp only [t_and,t_neg,t_mem,Language.Matrix.add_none,Language.Matrix.add_some,
      slot_mem,const_neg]
    exact unbounded (fun j => below P o j ∈ᴮ v c) i
  · apply iInf_congr
    intro i
    rw [truth_imp,t_and,bex_cut i (add v (below P o i)) none _ rfl,
      ball_cut i (add v (below P o i)) none _ rfl]
    simp only [t_mem,Language.Matrix.add_none,Language.Matrix.add_some]
    have u := approximate (fun j => below P o j ∈ᴮ v c) i
    rw [← u]
    congr 3
    apply iInf_congr
    intro j
    rw [bex_cut i (add (add v (below P o i)) (below P o j.val)) (some none) _ rfl]
    simp only [t_and,t_mem,Language.Matrix.add_none,Language.Matrix.add_some,slot_mem]

def hitValue (x c : Obj P) := ⨆ y : Obj P, y ∈ᴮ x ⊓ y ∈ᴮ c

theorem meets_truth (v : α → Obj P) (x c : α) :
    truth (FiniteHeight.meets x c) v = hitValue (v x) (v c) := by
  rw [FiniteHeight.meets,truth_exists]
  simp only [t_mem,Language.Matrix.add_none,Language.Matrix.add_some,hitValue]

theorem hit_iff {x c : Obj P} {Y : Points m → Value P}
    (e : (x =ᴮ (write Y).val).atCond p) :
    (hitValue x c).atCond p ↔ (⨆ i, Y i ⊓ (points P m).trace c i).atCond p := by
  rw [hitValue,some_at,some_at]
  constructor
  · intro h q l
    obtain ⟨r,k,y,a,b⟩ := h q l
    have u := mem_subst (eq_refl _ _) (Value.down _ (k.trans l) e) a
    obtain ⟨s,d,i,w,t⟩ := (raw_member ..).mp u r le_rfl
    exact ⟨s,d.trans k,i,w,mem_subst t (eq_refl _ _) (Value.down _ d b)⟩
  · intro h q l
    obtain ⟨r,k,i,a,b⟩ := h q l
    have u : ((points P m).trace (write Y).val i).atCond r := by
      rw [write,Coordinates.trace_write]
      exact a
    exact ⟨r,k,_,mem_subst (eq_refl _ _) (eq_flip (Value.down _ (k.trans l) e)) u,b⟩

def clubValue (m : ℕ) (c : Obj P) :=
  c ⊆ᴮ topSet P m ⊓ Tower.Full.club ((points P m).trace c)

theorem write_club (C : Points m → Value P) :
    (clubValue m (write C).val).atCond p ↔ ClubAt C p := by
  rw [clubValue,inf_at,and_iff_right (write_sub C p),write,Coordinates.trace_write,
    Tower.Full.club_iff]

theorem meets_of_stationary {x c : Obj P} {Y : Points m → Value P}
    (e : (x =ᴮ (write Y).val).atCond p)
    (st : StationaryAt Y p) (h : (clubValue m c).atCond p) : (hitValue x c).atCond p :=
  (hit_iff e).mpr (st p le_rfl _ ((Tower.Full.club_iff _).mp h.2))

theorem disjoint {x : Obj P} {Y : Points m → Value P}
    (e : (x =ᴮ (write Y).val).atCond p)
    (C : Set (Points m)) (h : IsClub C) (miss : ∀ i ∈ C, ((Y i)ᶜ).atCond p) :
    ∃ c : Entry m P, (clubValue m c.val ⊓ (hitValue x c.val)ᶜ).atCond p := by
  let t : Points m → Value P := fun i => Value.const P (i ∈ C)
  refine ⟨write t,(write_club _).mpr (StationaryName.ground h p),?_⟩
  intro q l a
  have u := (hit_iff (Value.down _ l e)).mp a
  rw [write,Coordinates.trace_write] at u
  obtain ⟨s,k,i,b,c⟩ := (some_at ..).mp u q le_rfl
  exact miss i c s (k.trans l) b

end Continuum.FiniteHeight.Template.Boolean
end
