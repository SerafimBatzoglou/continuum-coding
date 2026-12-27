import OmegaAD.GroundPattern

noncomputable section
namespace OmegaAD.Pattern
open Continuum Set Cardinal

theorem below_inc {a i : I} : i < inc a ↔ i ≤ a := by
  rw [← not_le,inc_le,not_lt]

theorem finite_nat (n : ℕ) : (Iic (nat n)).Finite := by
  induction n with
  | zero =>
    exact (finite_singleton _).subset fun i h => le_antisymm h (zero_le i)
  | succ n ih =>
    refine (ih.insert (nat (n+1))).subset ?_
    intro i h
    rcases (show i ≤ nat (n+1) from h).eq_or_lt with e|e
    · exact Or.inl e
    · rw [nat_succ,below_inc] at e
      exact Or.inr e

theorem ix_nat (m n : ℕ) : ∃ k, ix (nat m) (nat n) = nat k := by
  by_contra! h
  have big : range nat ⊆ Iio (ix (nat m) (nat n)) := by
    rintro _ ⟨k,rfl⟩
    have all : ∀ i ≤ nat k, ∃ v, i = nat v := by
      induction k with
      | zero => exact fun i l => ⟨0,le_antisymm l (zero_le i)⟩
      | succ k ih =>
        intro i e
        rcases e.eq_or_lt with e|e
        · exact ⟨_,e⟩
        · rw [nat_succ,below_inc] at e
          exact ih i e
    exact lt_of_not_ge fun l => (all _ l).elim h
  have inf := (infinite_range_of_injective nat.injective).mono big
  have sm : (Iic (max (nat m) (nat n))).Finite := by
    rcases le_total (nat m) (nat n) with l | l
    · rw [max_eq_right l]; exact finite_nat _
    · rw [max_eq_left l]; exact finite_nat _
  refine inf.not_finite (((sm.prod sm).image (fun t => ix t.1 t.2)).subset ?_)
  intro i hi
  obtain ⟨a,b,rfl⟩ := ix_onto i
  have e : max a b ≤ max (nat m) (nat n) :=
    ((ix_lt ..).mp hi).elim (fun t => t.le) fun t => t.1.le
  exact ⟨(a,b),max_le_iff.mp e,rfl⟩

def slot : Slot := fun n m => (ix_nat n m).choose

theorem slot_spec (n m : ℕ) : ix (nat n) (nat m) = nat (slot n m) :=
  (ix_nat n m).choose_spec

theorem slot_inj : PairInj slot := by
  intro n m u v h
  obtain ⟨e,f⟩ := ix_inj ((slot_spec n m).trans ((congrArg nat h).trans (slot_spec u v).symm))
  exact ⟨nat.injective e,nat.injective f⟩

theorem Start.nat_below {a : I} (s : Start a) (h : a ≠ nat 0) (n : ℕ) : nat n < a := by
  induction n with
  | zero => exact (zero_le a).lt_of_ne (Ne.symm h)
  | succ n ih =>
    rw [nat_succ]
    exact (inc_le.mpr ih).lt_of_ne fun eq => s ⟨_,eq⟩

theorem enumeration (a : I) : ∃ f : ℕ → Iio (length a), Function.Surjective f ∧
    (Start a → a ≠ nat 0 → Function.Injective f) := by
  have nz : nat 0 < length a := by
    unfold length
    split
    · exact (zero_le a).trans_lt (inc_higher _)
    · exact (zero_le a).lt_of_ne (Ne.symm ‹_›)
  let _ : Nonempty (Iio (length a)) := ⟨⟨_,nz⟩⟩
  let _ : Countable (Iio (length a)) := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp (Index.small _))
  by_cases e : Start a ∧ a ≠ nat 0
  · let g : ℕ → Iio (length a) := fun n => ⟨nat n,by
      simpa [length,e.2] using Start.nat_below e.1 e.2 n⟩
    let _ : Infinite (Iio (length a)) :=
      Infinite.of_injective g fun _ _ h => nat.injective (congrArg Subtype.val h)
    obtain ⟨E⟩ := Cardinal.eq.mp ((mk_nat).trans (mk_eq_aleph0 (Iio (length a))).symm)
    exact ⟨E,E.surjective,fun _ _ => E.injective⟩
  · obtain ⟨f,s⟩ := exists_surjective_nat (Iio (length a))
    exact ⟨f,s,fun h k => (e ⟨h,k⟩).elim⟩

def orders : Orders where
  f a n := ((enumeration a).choose n).val
  valid a n := ((enumeration a).choose n).property
  onto a i h := by
    obtain ⟨n,e⟩ := (enumeration a).choose_spec.1 ⟨i,h⟩
    exact ⟨n,congrArg Subtype.val e⟩

theorem orders_inj {a : I} (s : Start a) (h : a ≠ nat 0) :
    Function.Injective (orders.f a) :=
  fun _ _ e => (enumeration a).choose_spec.2 s h (Subtype.ext e)

theorem orders_zero (n : ℕ) : orders.f (nat 0) n = nat 0 := by
  have h := orders.valid (nat 0) n
  simp only [length, ↓reduceIte,below_inc] at h
  exact h.antisymm (zero_le _)
end OmegaAD.Pattern
