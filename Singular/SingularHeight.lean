import Continuum.CardinalLists
/-! Singular specialization of Paper I, FiniteHeight and Plateau.
    The finite lists remain in the imported namespace. -/
namespace Singular
open Cardinal Ordinal Continuum Continuum.Language Continuum.Language.Checks
noncomputable abbrev K : Cardinal.{0} := ℵ_ ω
abbrev Small (x : ZFSet.{0}) := x.card ≤ K
abbrev Inside (x : ZFSet.{0}) := x.Hereditarily (Small)
abbrev V := {x // Inside x}


theorem closed : Closed (Inside) := fun _ _ h e => h.mem e

theorem height : Inside = Height.At ((Order.succ K)) := by
  funext x
  exact propext (Height.at_succ (aleph0_le_aleph _) _).symm

def mem (x y : V) := x.val ∈ y.val

theorem small (x : V) : x.val.card ≤ K := x.property.self

theorem sub {x y : ZFSet.{0}} (h : x ⊆ y) (hy : Inside y) : Inside x :=
  ZFSet.hereditarily_iff.mpr ⟨(ZFSet.card_mono h).trans hy.self, fun _ hx => hy.mem (h hx)⟩

theorem ordinal_iff (x : V) : Ord mem x ↔ x.val.IsOrdinal := by
  have tr (a : V) : Trans mem a ↔ a.val.IsTransitive := by
    constructor
    · intro h u hu v hv
      have p := a.property.mem hu
      exact h ⟨u,p⟩ hu ⟨v,p.mem hv⟩ hv
    · exact fun h u hu v hv => h _ hu hv
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive, Checks.Ord, tr]
  exact and_congr_right' ⟨fun h u hu => (tr ⟨u,x.property.mem hu⟩).mp (h _ hu),
    fun h u hu => (tr u).mpr (h _ hu)⟩

theorem subset_iff (x y : V) : Checks.Subset mem x y ↔ x.val ⊆ y.val :=
  ⟨fun h u hu => h ⟨u,x.property.mem hu⟩ hu, fun h _ hu => h hu⟩

theorem ordinal_small (a : Ordinal.{0}) (s : a.card ≤ K) : Inside a.toZFSet :=
  Height.inside (ZFSet.isOrdinal_toZFSet a).isTransitive
    ((card_toZFSet a).le.trans s) _ (fun _ h => h)

noncomputable def ord (a : Ordinal.{0}) (s : a.card ≤ K) : V :=
  ⟨_, ordinal_small a s⟩

theorem ord_valid {a : Ordinal.{0}} {s : a.card ≤ K} : Ord mem (ord a s) :=
  (ordinal_iff _).mpr (ZFSet.isOrdinal_toZFSet _)

theorem mem_ord {a b : Ordinal.{0}} {s : a.card ≤ K} {t : b.card ≤ K} :
    mem (ord a s) (ord b t) ↔ a < b := toZFSet_mem_toZFSet_iff

theorem member_ord {a : Ordinal.{0}} {s : a.card ≤ K} {x : V} (h : mem x (ord a s)) :
    ∃ b : Ordinal.{0}, ∃ lt : b < a, ord b ((Ordinal.card_le_card lt.le).trans s) = x := by
  obtain ⟨b, lt, eq⟩ := mem_toZFSet_iff.mp h
  exact ⟨b,lt,Subtype.ext eq⟩

theorem ordinal_rep {x : V} (hx : Checks.Ord mem x) :
    ∃ a : Ordinal.{0}, ∃ s : a.card ≤ K, x = ord a s := by
  have eq := ((ordinal_iff _).mp hx).toZFSet_rank_eq
  refine ⟨x.val.rank, ?_, Subtype.ext eq.symm⟩
  rw [← card_toZFSet, eq]
  exact small x

theorem ord_card (a : Ordinal.{0}) (s : a.card ≤ K) : (ord a s).val.card = a.card :=
  card_toZFSet _

abbrev El (a : V) := {x : V // mem x a}
abbrev Idx (a : V) := Shrink.{0} a.val

noncomputable def index (a : V) : Idx a ≃ El a :=
  (equivShrink a.val).symm.trans {
    toFun x := ⟨⟨x.val, a.property.mem x.property⟩, x.property⟩
    invFun x := ⟨x.val.val, x.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }

theorem mk_idx (a : V) : #(Idx a) = a.val.card := rfl

theorem finite_pair (x y : V) : Inside {x.val, y.val} := by
  have ins (u v : ZFSet.{0}) (hu : Inside u) (hv : Inside v) : Inside (insert u v) := by
    refine ZFSet.hereditarily_iff.mpr ⟨ZFSet.card_insert_le.trans ?_, ?_⟩
    · exact (add_le_add_left hv.self 1).trans_eq (Cardinal.add_one_eq (aleph0_le_aleph _))
    · intro a ha
      rcases ZFSet.mem_insert_iff.mp ha with rfl | h
      · exact hu
      · exact hv.mem h
  apply ins _ _ x.property
  apply ins _ _ y.property
  exact ZFSet.hereditarily_iff.mpr ⟨by simp [Small], fun _ h => (ZFSet.notMem_empty _ h).elim⟩

noncomputable def duo (x y : V) : V := ⟨_, finite_pair x y⟩

theorem duo_valid (x y : V) : Duo mem (duo x y) x y := by
  have h (z) : mem z (duo x y) ↔ z = x ∨ z = y := by
    simp [mem, duo, Subtype.ext_iff]
  exact ⟨(h x).mpr (Or.inl rfl), (h y).mpr (Or.inr rfl), fun _ => (h _).mp⟩

noncomputable def pair (x y : V) := duo (duo x x) (duo x y)

theorem pair_valid (x y : V) : Pair mem (pair x y) x y := by
  obtain ⟨a,b,h⟩ := duo_valid (duo x x) (duo x y)
  refine ⟨⟨_,a,duo_valid x x⟩, ⟨_,b,duo_valid x y⟩, ?_⟩
  intro z hz
  rcases h _ hz with rfl | rfl
  · exact Or.inl (duo_valid _ _)
  · exact Or.inr (duo_valid _ _)

/-- Every family in V indexed by at most ℵ_m objects can be collected in V. -/
theorem collect {D : Type} (f : D → V) (s : #D ≤ K) :
    ∃ a : V, ∀ x, mem x a ↔ ∃ i, f i = x := by
  let g (i) := (f i).val
  have h : Inside (ZFSet.range g) := by
    have le := ZFSet.lift_card_range_le (f := g)
    simp only [Cardinal.lift_id] at le
    refine ZFSet.hereditarily_iff.mpr ⟨le.trans s, ?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hx
    exact (f i).property
  refine ⟨⟨_,h⟩, ?_⟩
  intro x
  simp only [mem, ZFSet.mem_range, g, Subtype.ext_iff]

theorem ext {x y : V} (h : ∀ z, mem z x ↔ mem z y) : x = y := by
  apply Subtype.ext
  apply ZFSet.ext
  exact fun z => ⟨fun hx => (h ⟨z,x.property.mem hx⟩).mp hx,
    fun hy => (h ⟨z,y.property.mem hy⟩).mpr hy⟩

theorem duo_eq {a b x y : V} (p : Duo mem a x y) (q : Duo mem b x y) : a = b := by
  have iff (w) (h : Duo mem w x y) (z) : mem z w ↔ z = x ∨ z = y := by
    refine ⟨h.2.2 z, ?_⟩
    rintro (rfl | rfl)
    · exact h.1
    · exact h.2.1
  exact ext fun z => (iff _ p z).trans (iff _ q z).symm

theorem pair_eq {p x y : V} (h : Pair mem p x y) : p = pair x y := by
  obtain ⟨⟨u,hu,du⟩,⟨v,hv,dv⟩,rest⟩ := h
  have a := duo_eq du (duo_valid x x)
  have b := duo_eq dv (duo_valid x y)
  subst u v
  apply duo_eq _ (duo_valid _ _)
  exact ⟨hu,hv,fun z hz => (rest z hz).imp
    (fun d => duo_eq d (duo_valid _ _)) (fun d => duo_eq d (duo_valid _ _))⟩

theorem pair_val (x y : V) : (pair x y).val = ZFSet.pair x.val y.val := by
  have eq : ({x.val,x.val} : ZFSet) = {x.val} := ZFSet.ext fun _ => by simp
  change ({{x.val,x.val},{x.val,y.val}} : ZFSet) = _
  rw [eq]
  rfl

theorem pair_inj {x y v w : V} (h : pair x y = pair v w) : x = v ∧ y = w := by
  have eq := congrArg Subtype.val h
  rw [pair_val,pair_val] at eq
  exact (ZFSet.pair_inj.mp eq).imp Subtype.ext Subtype.ext

theorem inj_iff (a b : V) : (∃ f, Inj mem a b f) ↔ a.val.card ≤ b.val.card := by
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

theorem list_iff (a b : V) : (∃ l, ListOf mem a b l) ↔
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


noncomputable def top := ord K.ord (card_ord K).le
theorem top_card : top.val.card = K := (ord_card _ _).trans (card_ord _)
noncomputable def zero := ord (ℵ₀ : Cardinal.{0}).ord ((card_ord _).le.trans (aleph0_le_aleph _))
theorem zero_card : zero.val.card = ℵ₀ := (ord_card _ _).trans (card_ord _)
theorem omega_iff (x : V) : Omega mem x ↔ x = zero := by
  have h := (Matrix.omega ()).absolute closed (fun _ => x)
  rw [Matrix.eval_omega,Matrix.eval_omega,FiniteHeight.omega_inV] at h
  have h0 : zero.val = Hereditary.O.val := by
    change (ℵ₀ : Cardinal.{0}).ord.toZFSet = _
    rw [ord_aleph0]
    rfl
  exact h.trans (by rw [Subtype.ext_iff,h0]; rfl)
theorem fresh_iff (a : V) :
    (∀ Y, ∃ x, Checks.Subset mem x a ∧ ¬ mem x Y) ↔
    (Order.succ K) ≤ 2 ^ a.val.card := by
  rw [Order.succ_le_iff,← ZFSet.card_powerset]
  constructor
  · intro fresh
    by_contra! le
    have h : Inside a.val.powerset :=
      ZFSet.hereditarily_iff.mpr ⟨le,fun _ hx => sub (ZFSet.mem_powerset.mp hx) a.property⟩
    obtain ⟨x,hx,no⟩ := fresh ⟨_,h⟩
    exact no (ZFSet.mem_powerset.mpr ((subset_iff _ _).mp hx))
  · intro lt Y
    by_contra! all
    have incl : a.val.powerset ⊆ Y.val := by
      intro x hx
      have h := ZFSet.mem_powerset.mp hx
      exact all ⟨x,sub h a.property⟩ ((subset_iff _ _).mpr h)
    exact lt.not_ge ((ZFSet.card_mono incl).trans (small Y))

abbrev Subsets (a : V) := {x // Checks.Subset mem x a}
abbrev Ords  := {i : V // Checks.Ord mem i}
abbrev Index  := ((Order.succ K)).ord.ToType

noncomputable def subsets (a : V) : Height.Idx a.val.powerset ≃ Subsets a :=
  (Height.enum _).trans {
    toFun x :=
      ⟨⟨x.val,sub (ZFSet.mem_powerset.mp x.property) a.property⟩,
        (subset_iff _ _).mpr (ZFSet.mem_powerset.mp x.property)⟩
    invFun x := ⟨x.val.val,ZFSet.mem_powerset.mpr ((subset_iff _ _).mp x.property)⟩
    left_inv _ := rfl
    right_inv _ := rfl }

theorem size_ord (x : Ords) : x.val.val.rank < ((Order.succ K)).ord := by
  have h := (ordinal_iff _).mp x.property
  rw [lt_ord, Order.lt_succ_iff,← card_toZFSet,h.toZFSet_rank_eq]
  exact small _

noncomputable def ordinalIndex : Ords ≃ Index := by
  let f := (LT.lt : Index → Index → Prop)
  have bound (x : Ords) : x.val.val.rank < Ordinal.type f := by
    change x.val.val.rank < typeLT ((Order.succ K)).ord.ToType
    rw [type_toType]
    exact size_ord x
  let g := fun x => Ordinal.enum f ⟨_,bound x⟩
  apply Equiv.ofBijective g
  constructor
  · intro x y h
    have eq := congrArg Subtype.val ((Ordinal.enum f).injective h)
    exact Subtype.ext (Subtype.ext ((((ordinal_iff _).mp x.property).rank_inj
      ((ordinal_iff _).mp y.property)).mp eq))
  · intro i
    let t := (Ordinal.enum f).symm i
    have le : t.val.card ≤ K := by
      have h := t.property
      change t.val < typeLT ((Order.succ K)).ord.ToType at h
      have lt := lt_of_lt_of_eq h (type_toType _)
      have e := lt_ord.mp lt
      exact Order.lt_succ_iff.mp e
    let x : Ords := ⟨ord t.val le,ord_valid (s := le)⟩
    refine ⟨x,?_⟩
    apply (Ordinal.enum f).symm.injective
    unfold g
    rw [RelIso.symm_apply_apply]
    exact Subtype.ext (Ordinal.rank_toZFSet t.val)

theorem top_bound (u : Subsets (top) ↪ Ords) :
    2 ^ K ≤ (Order.succ K) := by
  let f := (subsets (top)).toEmbedding.trans (u.trans (ordinalIndex).toEmbedding)
  have h := mk_le_of_injective f.injective
  change (top).val.powerset.card ≤ #((Order.succ K)).ord.ToType at h
  rwa [ZFSet.card_powerset,top_card,mk_ord_toType] at h

/-- Repetitions of outputs are harmless. Coverage and single-valuedness
already give the upper bound. -/
theorem via_graph (G : V → V → Prop)
    (covers : ∀ x, Checks.Subset mem x (top) → ∃ b, Checks.Ord mem b ∧ G b x)
    (unique : ∀ b x y, G b x → G b y → x = y) : 2 ^ K ≤ (Order.succ K) := by
  choose f h g using fun x : Subsets (top) => covers _ x.property
  apply top_bound
  refine ⟨fun x => ⟨f x,h x⟩,?_⟩
  intro x y eq
  have e : f x = f y := congrArg Subtype.val eq
  exact Subtype.ext (unique _ _ _ (g x) (by rw [e]; exact g y))


end Singular
