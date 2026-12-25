module

public import Continuum.Absoluteness

/-!
# The finite heights in Section 2

V m is the hereditary universe at the successor of ℵ_m. Bounded
matrices on this structure also have their ordinary ambient meaning.
-/

@[expose] public section
namespace Continuum.FiniteHeight
open Cardinal Ordinal Language Language.Checks

noncomputable abbrev base (m : ℕ) : Cardinal.{0} := ℵ_ (m : Ordinal.{0})

theorem succ (m) : Order.succ (base m) = base (m+1) := by
  simp only [base,succ_aleph,Nat.cast_add,Nat.cast_one]

theorem mono {i j} (h : i ≤ j) : base i ≤ base j :=
  aleph_le_aleph.mpr (Nat.cast_le.mpr h)

theorem strict {i j} (h : i < j) : base i < base j :=
  aleph_lt_aleph.mpr (Nat.cast_lt.mpr h)

theorem base0 : base 0 = ℵ₀ := by simp [base]

abbrev Small (m : ℕ) (x : ZFSet.{0}) := x.card ≤ base m
abbrev In (m : ℕ) (x : ZFSet.{0}) := x.Hereditarily (Small m)
abbrev V (m : ℕ) := {x // In m x}

variable {m : ℕ}

theorem closed (m) : Closed (In m) := fun _ _ h e => h.mem e

theorem height (m) : In m = Height.At (base (m+1)) := by
  rw [← succ]
  funext x
  exact propext (Height.at_succ (aleph0_le_aleph _) _).symm

def mem (x y : V m) := x.val ∈ y.val

theorem small (x : V m) : x.val.card ≤ base m := x.property.self

theorem sub {x y : ZFSet.{0}} (h : x ⊆ y) (hy : In m y) : In m x :=
  ZFSet.hereditarily_iff.mpr ⟨(ZFSet.card_mono h).trans hy.self, fun _ hx => hy.mem (h hx)⟩

theorem ordinal_iff (x : V m) : Ord mem x ↔ x.val.IsOrdinal := by
  have tr (a : V m) : Trans mem a ↔ a.val.IsTransitive := by
    constructor
    · intro h u hu v hv
      have p := a.property.mem hu
      exact h ⟨u,p⟩ hu ⟨v,p.mem hv⟩ hv
    · exact fun h u hu v hv => h _ hu hv
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive, Checks.Ord, tr]
  exact and_congr_right' ⟨fun h u hu => (tr ⟨u,x.property.mem hu⟩).mp (h _ hu),
    fun h u hu => (tr u).mpr (h _ hu)⟩

theorem subset_iff (x y : V m) : Checks.Subset mem x y ↔ x.val ⊆ y.val :=
  ⟨fun h u hu => h ⟨u,x.property.mem hu⟩ hu, fun h _ hu => h hu⟩

theorem ordinal_small (a : Ordinal.{0}) (s : a.card ≤ base m) : In m a.toZFSet :=
  Height.inside (ZFSet.isOrdinal_toZFSet a).isTransitive
    ((card_toZFSet a).le.trans s) _ (fun _ h => h)

noncomputable def ord (a : Ordinal.{0}) (s : a.card ≤ base m) : V m :=
  ⟨_, ordinal_small a s⟩

theorem ord_valid {a : Ordinal.{0}} {s : a.card ≤ base m} : Ord mem (ord a s) :=
  (ordinal_iff _).mpr (ZFSet.isOrdinal_toZFSet _)

theorem mem_ord {a b : Ordinal.{0}} {s : a.card ≤ base m} {t : b.card ≤ base m} :
    mem (ord a s) (ord b t) ↔ a < b := toZFSet_mem_toZFSet_iff

theorem member_ord {a : Ordinal.{0}} {s : a.card ≤ base m} {x : V m} (h : mem x (ord a s)) :
    ∃ b : Ordinal.{0}, ∃ lt : b < a, ord b ((Ordinal.card_le_card lt.le).trans s) = x := by
  obtain ⟨b, lt, eq⟩ := mem_toZFSet_iff.mp h
  exact ⟨b,lt,Subtype.ext eq⟩

theorem ordinal_rep {x : V m} (hx : Checks.Ord mem x) :
    ∃ a : Ordinal.{0}, ∃ s : a.card ≤ base m, x = ord a s := by
  have eq := ((ordinal_iff _).mp hx).toZFSet_rank_eq
  refine ⟨x.val.rank, ?_, Subtype.ext eq.symm⟩
  rw [← card_toZFSet, eq]
  exact small x

theorem ord_card (a : Ordinal.{0}) (s : a.card ≤ base m) : (ord a s).val.card = a.card :=
  card_toZFSet _

noncomputable def actual (m i : ℕ) (h : i ≤ m) : V m :=
  ord (base i).ord ((card_ord _).le.trans (mono h))

theorem actual_card (i : ℕ) (h : i ≤ m) : (actual m i h).val.card = base i :=
  (ord_card _ _).trans (card_ord _)

theorem actual_mem {i j} (hi : i ≤ m) (hj : j ≤ m) (lt : i < j) :
    mem (actual m i hi) (actual m j hj) := mem_ord.mpr (ord_lt_ord.mpr (strict lt))

noncomputable def zeroHeight (m : ℕ) := actual m 0 (Nat.zero_le _)

theorem zero_val (m) : (zeroHeight m).val = Hereditary.O.val := by
  change (base 0).ord.toZFSet = _
  rw [base0,ord_aleph0]
  rfl

theorem omega_inV (x : ZFSet.{0}) : Omega belongs x ↔ x = Hereditary.O.val := by
  have full : Omega belongs Hereditary.O.val := by
    let p := Matrix.omega ()
    have h : p.eval Hereditary.mem (fun _ => Hereditary.O) :=
      (Matrix.eval_omega ..).mpr Hereditary.omega_valid
    exact (Matrix.eval_omega ..).mp ((p.absolute closed₃ _).mp h)
  constructor
  · intro h
    have ordX := ZFSet.isOrdinal_iff_forall_mem_isTransitive.mpr h.1
    rcases lt_trichotomy x.rank ω with lt|eq|gt
    · have hx : x ∈ Hereditary.O.val := by
        change x ∈ (ω : Ordinal.{0}).toZFSet
        exact mem_toZFSet_iff.mpr ⟨_,lt,ordX.toZFSet_rank_eq⟩
      exact (full.2.2 _ hx h.2.1).elim
    · rw [← ordX.toZFSet_rank_eq,eq]; rfl
    · have ho : Hereditary.O.val ∈ x := by
        rw [← ordX.toZFSet_rank_eq]
        exact toZFSet_mem_toZFSet_iff.mpr gt
      exact (h.2.2 _ ho full.2.1).elim
  · rintro rfl
    exact full

theorem omega_iff (x : V m) : Omega mem x ↔ x = zeroHeight m := by
  have h := (Matrix.omega ()).absolute (closed m) (fun _ => x)
  rw [Matrix.eval_omega,Matrix.eval_omega,omega_inV] at h
  exact h.trans (by rw [Subtype.ext_iff,zero_val]; rfl)

abbrev El (a : V m) := {x : V m // mem x a}
abbrev Idx (a : V m) := Shrink.{0} a.val

noncomputable def index (a : V m) : Idx a ≃ El a :=
  (equivShrink a.val).symm.trans {
    toFun x := ⟨⟨x.val, a.property.mem x.property⟩, x.property⟩
    invFun x := ⟨x.val.val, x.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }

theorem mk_idx (a : V m) : #(Idx a) = a.val.card := rfl

theorem finite_pair (x y : V m) : In m {x.val, y.val} := by
  have ins (u v : ZFSet.{0}) (hu : In m u) (hv : In m v) : In m (insert u v) := by
    refine ZFSet.hereditarily_iff.mpr ⟨ZFSet.card_insert_le.trans ?_, ?_⟩
    · exact (add_le_add_left hv.self 1).trans_eq (Cardinal.add_one_eq (aleph0_le_aleph _))
    · intro a ha
      rcases ZFSet.mem_insert_iff.mp ha with rfl | h
      · exact hu
      · exact hv.mem h
  apply ins _ _ x.property
  apply ins _ _ y.property
  exact ZFSet.hereditarily_iff.mpr ⟨by simp [Small], fun _ h => (ZFSet.notMem_empty _ h).elim⟩

noncomputable def duo (x y : V m) : V m := ⟨_, finite_pair x y⟩

theorem duo_valid (x y : V m) : Duo mem (duo x y) x y := by
  have h (z) : mem z (duo x y) ↔ z = x ∨ z = y := by
    simp [mem, duo, Subtype.ext_iff]
  exact ⟨(h x).mpr (Or.inl rfl), (h y).mpr (Or.inr rfl), fun _ => (h _).mp⟩

noncomputable def pair (x y : V m) := duo (duo x x) (duo x y)

theorem pair_valid (x y : V m) : Pair mem (pair x y) x y := by
  obtain ⟨a,b,h⟩ := duo_valid (duo x x) (duo x y)
  refine ⟨⟨_,a,duo_valid x x⟩, ⟨_,b,duo_valid x y⟩, ?_⟩
  intro z hz
  rcases h _ hz with rfl | rfl
  · exact Or.inl (duo_valid _ _)
  · exact Or.inr (duo_valid _ _)

/-- Every family in V m indexed by at most ℵ_m objects can be collected in V m. -/
theorem collect {D : Type} (f : D → V m) (s : #D ≤ base m) :
    ∃ a : V m, ∀ x, mem x a ↔ ∃ i, f i = x := by
  let g (i) := (f i).val
  have h : In m (ZFSet.range g) := by
    have le := ZFSet.lift_card_range_le (f := g)
    simp only [Cardinal.lift_id] at le
    refine ZFSet.hereditarily_iff.mpr ⟨le.trans s, ?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hx
    exact (f i).property
  refine ⟨⟨_,h⟩, ?_⟩
  intro x
  simp only [mem, ZFSet.mem_range, g, Subtype.ext_iff]

theorem ext {x y : V m} (h : ∀ z, mem z x ↔ mem z y) : x = y := by
  apply Subtype.ext
  apply ZFSet.ext
  exact fun z => ⟨fun hx => (h ⟨z,x.property.mem hx⟩).mp hx,
    fun hy => (h ⟨z,y.property.mem hy⟩).mpr hy⟩

theorem duo_eq {a b x y : V m} (p : Duo mem a x y) (q : Duo mem b x y) : a = b := by
  have iff (w) (h : Duo mem w x y) (z) : mem z w ↔ z = x ∨ z = y := by
    refine ⟨h.2.2 z, ?_⟩
    rintro (rfl | rfl)
    · exact h.1
    · exact h.2.1
  exact ext fun z => (iff _ p z).trans (iff _ q z).symm

theorem pair_eq {p x y : V m} (h : Pair mem p x y) : p = pair x y := by
  obtain ⟨⟨u,hu,du⟩,⟨v,hv,dv⟩,rest⟩ := h
  have a := duo_eq du (duo_valid x x)
  have b := duo_eq dv (duo_valid x y)
  subst u v
  apply duo_eq _ (duo_valid _ _)
  exact ⟨hu,hv,fun z hz => (rest z hz).imp
    (fun d => duo_eq d (duo_valid _ _)) (fun d => duo_eq d (duo_valid _ _))⟩

theorem pair_val (x y : V m) : (pair x y).val = ZFSet.pair x.val y.val := by
  have eq : ({x.val,x.val} : ZFSet) = {x.val} := ZFSet.ext fun _ => by simp
  change ({{x.val,x.val},{x.val,y.val}} : ZFSet) = _
  rw [eq]
  rfl

theorem pair_inj {x y v w : V m} (h : pair x y = pair v w) : x = v ∧ y = w := by
  have eq := congrArg Subtype.val h
  rw [pair_val,pair_val] at eq
  exact (ZFSet.pair_inj.mp eq).imp Subtype.ext Subtype.ext

theorem inj_iff (a b : V m) : (∃ f, Inj mem a b f) ↔ a.val.card ≤ b.val.card := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨e⟩ := embedding mem hf
    exact mk_le_of_injective (((index a).toEmbedding.trans e).trans
      (index b).symm.toEmbedding).injective
  · intro le
    obtain ⟨e⟩ : Nonempty (Idx a ↪ Idx b) := (Cardinal.le_def _ _).mp le
    let x (i) := (index a i).val
    let y (i) := (index b (e i)).val
    obtain ⟨f,hf⟩ := collect (fun i => pair (x i) (y i)) (small a)
    have eq {u v} (h : Link mem f u v) : ∃ i, x i = u ∧ y i = v := by
      obtain ⟨p,hp,h⟩ := h
      obtain ⟨i,hi⟩ := (hf _).mp hp
      exact ⟨i,pair_inj (hi.trans (pair_eq h))⟩
    refine ⟨f, ?_, ?_⟩
    · intro u hu
      obtain ⟨i,hi⟩ := (index a).surjective ⟨u,hu⟩
      have ux : x i = u := congrArg Subtype.val hi
      rw [← ux]
      exact ⟨y i,(index b _).property,_,(hf _).mpr ⟨i,rfl⟩,pair_valid _ _⟩
    · intro v _ u _ w _ hu hw
      obtain ⟨i, rfl, h⟩ := eq hu
      obtain ⟨k, rfl, l⟩ := eq hw
      exact congrArg x (e.injective ((index b).injective (Subtype.ext (h.trans l.symm))))

theorem list_iff (a b : V m) : (∃ l, ListOf mem a b l) ↔
    ∀ x, mem x a → x.val.card ≤ b.val.card := by
  constructor
  · rintro ⟨l,h⟩ x hx
    obtain ⟨f,_,hf⟩ := h x hx
    exact (inj_iff _ _).mp ⟨f,hf⟩
  · intro h
    choose f hf using fun i : Idx a => (inj_iff _ _).mpr (h _ (index a i).property)
    obtain ⟨l,hl⟩ := collect f (small a)
    refine ⟨l, ?_⟩
    intro u hu
    obtain ⟨i,hi⟩ := (index a).surjective ⟨u,hu⟩
    exact ⟨f i,(hl _).mpr ⟨i,rfl⟩,by simpa [hi] using hf i⟩

end Continuum.FiniteHeight
