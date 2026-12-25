module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Cardinal.Cofinality.Club

/-!
# A delta-system lemma with indexed repetitions

Close a small family of indices under maximal systems for all the small
roots visible so far. The trace of a fresh support on the final union
is seen early, contradicting maximality if all systems are small.
-/

@[expose] public section
namespace Continuum.Delta
open Cardinal Set

variable {V I X : Type} {τ : Cardinal.{0}}

def System (s : I → Set V) (r : Set V) (t : Set I) : Prop :=
  (∀ i ∈ t, r ⊆ s i) ∧ ∀ i ∈ t, ∀ j ∈ t, i ≠ j → s i ∩ s j ⊆ r

theorem maximal_system (s : I → Set V) (r : Set V) :
    ∃ t : Set I, System s r t ∧
      ∀ i, r ⊆ s i → (∀ j ∈ t, s i ∩ s j ⊆ r) → i ∈ t := by
  let S : Set (Set I) := {t | System s r t}
  have upper (c : Set (Set I)) (hc : c ⊆ S) (chain : IsChain (· ⊆ ·) c) :
      ∃ t ∈ S, ∀ x ∈ c, x ⊆ t := by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun x hx => subset_sUnion_of_mem hx⟩
    · intro i hi
      obtain ⟨a, ha, ia⟩ := mem_sUnion.mp hi
      exact (hc ha).1 i ia
    · intro i hi j hj ne
      obtain ⟨a, ha, ia⟩ := mem_sUnion.mp hi
      obtain ⟨b, hb, jb⟩ := mem_sUnion.mp hj
      obtain ⟨z, hz, az, bz⟩ := chain.directedOn a ha b hb
      exact (hc hz).2 i (az ia) j (bz jb) ne
  obtain ⟨t, ht, hm⟩ := zorn_subset S upper
  refine ⟨t, ht, ?_⟩
  intro i sub meet
  have ins : insert i t ∈ S := by
    constructor
    · intro j hj
      rcases hj with rfl | hj
      · exact sub
      · exact ht.1 j hj
    · intro j hj k hk ne
      rcases hj with rfl | hj <;> rcases hk with rfl | hk
      · exact (ne rfl).elim
      · exact meet k hk
      · rw [inter_comm]; exact meet j hj
      · exact ht.2 _ hj _ hk ne
  exact hm ins (subset_insert _ _) (mem_insert _ _)

abbrev Roots (τ : Cardinal.{0}) (u : Set V) := {r : Set V // r ⊆ u ∧ #r < τ}

def FewRoots (τ : Cardinal.{0}) (V : Type) : Prop :=
  ∀ u : Set V, #u ≤ τ → #(Roots τ u) ≤ τ

theorem union_bound (inf : ℵ₀ ≤ τ) {f : X → Set V} (size : #X ≤ τ)
    (small : ∀ x, #(f x) ≤ τ) : #(⋃ x, f x) ≤ τ :=
  (mk_iUnion_le f).trans ((mul_le_mul' size (ciSup_le' small)).trans_eq (mul_eq_self inf))

/-- Thinning by a small set of possible values. -/
theorem thin (inf : ℵ₀ ≤ τ) (s : Set I) (big : τ < #s)
    (f : I → X) (small : #X ≤ τ) : ∃ t : Set I, t ⊆ s ∧ τ < #t ∧ ∀ i ∈ t, ∀ j ∈ t, f i = f j := by
  let fiber (x) := {i | i ∈ s ∧ f i = x}
  by_cases ex : ∃ x, τ < #(fiber x)
  · obtain ⟨x, hx⟩ := ex
    exact ⟨fiber x, fun _ hi => hi.1, hx, fun _ hi _ hj => hi.2.trans hj.2.symm⟩
  push Not at ex
  have h : s ⊆ ⋃ x, fiber x := fun i hi => mem_iUnion.mpr ⟨f i, hi, rfl⟩
  exact (big.not_ge ((mk_le_mk_of_subset h).trans (union_bound inf small ex))).elim

/-- A family of size below τ in a union of τ stages occurs before
some fixed stage. No monotonicity of the stages is necessary. -/
theorem bounded_stage (reg : τ.IsRegular) (a : τ.ord.ToType → Set V) {r : Set V}
    (small : #r < τ) (sub : r ⊆ ⋃ i, a i) :
    ∃ k, r ⊆ ⋃ i : {j // j < k}, a i.val := by
  choose f hf using fun x : r => mem_iUnion.mp (sub x.property)
  have ncf : ¬ IsCofinal (range f) := by
    intro h
    have le := (Order.cof_le h).trans mk_range_le
    rw [Ordinal.cof_toType, reg.cof_ord] at le
    exact small.not_ge le
  unfold IsCofinal at ncf
  push Not at ncf
  obtain ⟨k, hk⟩ := ncf
  refine ⟨k, ?_⟩
  intro x hx
  let u : r := ⟨x,hx⟩
  exact mem_iUnion.mpr ⟨⟨f u, hk _ (mem_range_self u)⟩, hf u⟩

/-- The support bound τ can be strictly smaller than the number of
possible roots. The latter need not be regular. -/
theorem large_system_at {ν : Cardinal.{0}} (reg : τ.IsRegular) (le : τ ≤ ν)
    (few : ∀ u : Set V, #u ≤ ν → #(Roots τ u) ≤ ν)
    (s : I → Set V) (big : ν < #I) (small : ∀ i, #(s i) < τ) :
    ∃ r t, System s r t ∧ ν < #t := by
  have inf := reg.aleph0_le.trans le
  choose pick valid saturated using maximal_system s
  by_contra! bad
  have size (r) : #(pick r) ≤ ν := bad r (pick r) (valid r)
  let J := τ.ord.ToType
  have js : #J ≤ ν := (mk_ord_toType τ).le.trans le
  let body (k : J) (a : ∀ j : J, j < k → Set I) : Set I :=
    let old := ⋃ j : {i // i < k}, a j.val j.property
    let seen := ⋃ j : old, s j.val
    ⋃ r : Roots τ seen, pick r.val
  let A := wellFounded_lt.fix (C := fun _ => Set I) body
  let U (k) := ⋃ j : A k, s j.val
  have eq (k : J) : A k = ⋃ r : Roots τ (⋃ j : {i // i < k}, U j.val), pick r.val := by
    have h : (⋃ j : (⋃ i : {i // i < k}, A i.val), s j.val) =
        ⋃ i : {i // i < k}, U i.val := by
      ext v
      simp only [U, mem_iUnion, Subtype.exists]
      grind
    conv => lhs; unfold A; rw [WellFounded.fix_eq]
    unfold body
    dsimp only
    unfold A at h
    rw [h]
  have bound (k : J) : #(A k) ≤ ν := by
    refine wellFounded_lt.induction (C := fun x : J => #(A x) ≤ ν) k ?_
    intro k ih
    rw [eq]
    refine union_bound inf (few _ ?_) (fun r => size r.val)
    refine union_bound inf ((mk_subtype_le _).trans js) ?_
    intro j
    exact union_bound inf (ih _ j.property) (fun i => (small i.val).le.trans le)
  have notall : ¬ ∀ i, i ∈ ⋃ k, A k := by
    intro h
    have hb := union_bound inf js bound
    rw [Set.eq_univ_of_forall h, mk_univ] at hb
    exact big.not_ge hb
  obtain ⟨i, hi⟩ := not_forall.mp notall
  let r := s i ∩ ⋃ k, U k
  have rs : #r < τ := lt_of_le_of_lt (mk_le_mk_of_subset inter_subset_left) (small i)
  obtain ⟨k, hk⟩ := bounded_stage reg U rs inter_subset_right
  have incl : pick r ⊆ A k := by
    rw [eq]
    exact subset_iUnion (fun r' : Roots τ (⋃ j : {i // i < k}, U j.val) =>
      pick r'.val) ⟨r, hk, rs⟩
  apply hi
  apply mem_iUnion.mpr
  refine ⟨k, incl (saturated r i inter_subset_left ?_)⟩
  intro j hj v hv
  exact ⟨hv.1, mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨⟨j, incl hj⟩, hv.2⟩⟩⟩

theorem large_system (reg : τ.IsRegular) (few : FewRoots τ V)
    (s : I → Set V) (big : τ < #I) (small : ∀ i, #(s i) < τ) :
    ∃ r t, System s r t ∧ τ < #t :=
  large_system_at reg le_rfl few s big small

theorem finite_roots : FewRoots ℵ₀ V := by
  intro u hu
  let _ : Countable u := mk_le_aleph0_iff.mp hu
  have ff (r : Roots ℵ₀ u) : ((Subtype.val : u → V) ⁻¹' r.val).Finite :=
    (lt_aleph0_iff_set_finite.mp r.property.2).preimage Subtype.val_injective.injOn
  let f := fun r => (ff r).toFinset
  have inj : Function.Injective f := by
    intro r s he
    have eq (x : u) : x.val ∈ r.val ↔ x.val ∈ s.val := by
      change x ∈ Subtype.val ⁻¹' r.val ↔ x ∈ Subtype.val ⁻¹' s.val
      rw [← (ff r).mem_toFinset, ← (ff s).mem_toFinset]
      change x ∈ f r ↔ x ∈ f s
      rw [he]
    exact Subtype.ext (Set.ext fun x => ⟨fun h => (eq ⟨x,r.property.1 h⟩).mp h,
      fun h => (eq ⟨x,s.property.1 h⟩).mpr h⟩)
  exact mk_le_aleph0_iff.mpr inj.countable

theorem finite_system (s : I → Set V) (big : ℵ₀ < #I) (small : ∀ i, (s i).Finite) :
    ∃ r t, System s r t ∧ ℵ₀ < #t :=
  large_system isRegular_aleph0 finite_roots s big fun i =>
    lt_aleph0_iff_set_finite.mpr (small i)

/-- Bound the possible roots by coding each as a partial list in its
ambient set. Empty roots use the everywhere-undefined list. -/
theorem successor_roots (inf : ℵ₀ ≤ τ)
    (arith : Order.succ τ ^ τ ≤ Order.succ τ) : FewRoots (Order.succ τ) V := by
  intro u hu
  have reps (r : Roots (Order.succ τ) u) :
      ∃ f : τ.ord.ToType → Option u,
        ∀ v, v ∈ r.val ↔ ∃ j x, f j = some x ∧ x.val = v := by
    have le : #r.val ≤ #τ.ord.ToType := by
      rw [mk_ord_toType]
      exact Order.lt_succ_iff.mp r.property.2
    obtain ⟨e⟩ := (le_def _ _).mp le
    let g (x : r.val) : Option u := some ⟨x.val, r.property.1 x.property⟩
    let f := Function.extend e g (fun _ => none)
    refine ⟨f, fun v => ?_⟩
    constructor
    · intro hv
      let x : r.val := ⟨v,hv⟩
      exact ⟨e x, ⟨v, r.property.1 hv⟩, e.injective.extend_apply g _ x, rfl⟩
    · rintro ⟨j, x, hj, rfl⟩
      by_cases he : ∃ i, e i = j
      · obtain ⟨i,rfl⟩ := he
        unfold f at hj
        rw [e.injective.extend_apply] at hj
        have hx : (⟨i.val, r.property.1 i.property⟩ : u) = x := Option.some.inj hj
        rw [← hx]
        exact i.property
      · unfold f at hj
        rw [Function.extend_apply' _ _ _ he] at hj
        contradiction
  choose f hf using reps
  have inj : Function.Injective f := by
    intro r s he
    apply Subtype.ext
    ext v
    rw [hf r, hf s, he]
  refine (mk_le_of_injective inj).trans ?_
  rw [mk_arrow, lift_id, lift_id, mk_ord_toType, mk_option]
  have hle := (add_le_add_left hu 1).trans_eq (add_one_eq (inf.trans (Order.le_succ τ)))
  exact (power_le_power_right hle).trans arith

theorem powerset_system (inf : ℵ₀ ≤ τ) (exp : 2 ^ τ = Order.succ τ)
    (s : I → Set V) (big : Order.succ τ < #I) (small : ∀ i, #(s i) ≤ τ) :
    ∃ r t, System s r t ∧ Order.succ τ < #t := by
  have arith : Order.succ τ ^ τ ≤ Order.succ τ := by
    rw [← exp, ← power_mul, mul_eq_self inf]
  exact large_system (isRegular_succ inf) (successor_roots inf arith)
    s big fun i => Order.lt_succ_iff.mpr (small i)

end Continuum.Delta
