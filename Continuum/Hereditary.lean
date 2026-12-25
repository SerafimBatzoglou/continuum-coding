module

public import Continuum.Outer
public import Continuum.Paired
public import Mathlib.SetTheory.ZFC.Ordinal

/-! # The hereditary universe and the two cardinal guards -/

@[expose] public section
namespace Continuum.Hereditary
open Cardinal Ordinal Language Language.Checks

abbrev SmallSet (x : ZFSet.{0}) := x.card ≤ ℵ_ 2
abbrev InH (x : ZFSet.{0}) := x.Hereditarily SmallSet
abbrev H := {x : ZFSet.{0} // InH x}
def mem (x y : H) : Prop := x.val ∈ y.val

theorem small (x : H) : x.val.card ≤ ℵ_ 2 := x.property.self

theorem ordinal_iff (x : H) : Ord mem x ↔ x.val.IsOrdinal := by
  have tr (a : H) : Trans mem a ↔ a.val.IsTransitive := by
    constructor
    · intro h u hu v hv
      have m := a.property.mem hu
      exact h ⟨u,m⟩ hu ⟨v,m.mem hv⟩ hv
    · exact fun h u hu v hv => h _ hu hv
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive, Checks.Ord, tr]
  exact and_congr_right' ⟨fun h u hu => (tr ⟨u,x.property.mem hu⟩).mp (h _ hu),
    fun h u hu => (tr u).mpr (h _ hu)⟩

theorem subset_iff (x y : H) : Checks.Subset mem x y ↔ x.val ⊆ y.val :=
  ⟨fun h u hu => h ⟨u,x.property.mem hu⟩ hu, fun h _ hu => h hu⟩

theorem ordinal_small (a : Ordinal.{0}) (s : a.card ≤ ℵ_ 2) : InH a.toZFSet := by
  induction a using (wellFounded_lt (α := Ordinal.{0})).induction with
  | h a ih =>
    refine ZFSet.hereditarily_iff.mpr ⟨(card_toZFSet a).le.trans s, ?_⟩
    intro x hx
    obtain ⟨b, lt, rfl⟩ := mem_toZFSet_iff.mp hx
    exact ih b lt ((Ordinal.card_le_card lt.le).trans s)

noncomputable def ord (a : Ordinal.{0}) (s : a.card ≤ ℵ_ 2) : H :=
  ⟨_, ordinal_small a s⟩

theorem ord_valid {a : Ordinal.{0}} {s} : Ord mem (ord a s) :=
  (ordinal_iff _).mpr (ZFSet.isOrdinal_toZFSet _)

theorem mem_ord {a b : Ordinal.{0}} {s t} :
    mem (ord a s) (ord b t) ↔ a < b := toZFSet_mem_toZFSet_iff

theorem member_ord {a : Ordinal.{0}} {s} {x : H} (h : mem x (ord a s)) :
    ∃ b : Ordinal.{0}, ∃ lt : b < a, ord b ((Ordinal.card_le_card lt.le).trans s) = x := by
  obtain ⟨b, lt, eq⟩ := mem_toZFSet_iff.mp h
  exact ⟨b,lt,Subtype.ext eq⟩

abbrev El (a : H) := {x : H // mem x a}
abbrev Idx (a : H) := Shrink.{0} a.val

noncomputable def index (a : H) : Idx a ≃ El a :=
  (equivShrink a.val).symm.trans {
    toFun x := ⟨⟨x.val, a.property.mem x.property⟩, x.property⟩
    invFun x := ⟨x.val.val, x.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }

theorem mk_idx (a : H) : #(Idx a) = a.val.card := rfl

theorem finite_pair (x y : H) : InH {x.val, y.val} := by
  have ins (u v : ZFSet.{0}) (hu : InH u) (hv : InH v) : InH (insert u v) := by
    refine ZFSet.hereditarily_iff.mpr ⟨ZFSet.card_insert_le.trans ?_, ?_⟩
    · exact (add_le_add_left hv.self 1).trans_eq (Cardinal.add_one_eq (aleph0_le_aleph _))
    · intro a ha
      rcases ZFSet.mem_insert_iff.mp ha with rfl | h
      · exact hu
      · exact hv.mem h
  apply ins _ _ x.property
  apply ins _ _ y.property
  exact ZFSet.hereditarily_iff.mpr ⟨by simp [SmallSet], fun _ h => (ZFSet.notMem_empty _ h).elim⟩

noncomputable def duo (x y : H) : H := ⟨_, finite_pair x y⟩

theorem duo_valid (x y : H) : Duo mem (duo x y) x y := by
  have h (z) : mem z (duo x y) ↔ z = x ∨ z = y := by
    simp [mem, duo, Subtype.ext_iff]
  exact ⟨(h x).mpr (Or.inl rfl), (h y).mpr (Or.inr rfl), fun _ => (h _).mp⟩

noncomputable def pair (x y : H) := duo (duo x x) (duo x y)

theorem pair_valid (x y : H) : Pair mem (pair x y) x y := by
  obtain ⟨a,b,h⟩ := duo_valid (duo x x) (duo x y)
  refine ⟨⟨_,a,duo_valid x x⟩, ⟨_,b,duo_valid x y⟩, ?_⟩
  intro z hz
  rcases h _ hz with rfl | rfl
  · exact Or.inl (duo_valid _ _)
  · exact Or.inr (duo_valid _ _)

/-- Every family in H indexed by at most κ objects can be collected in H. -/
theorem collect {D : Type} (f : D → H) (s : #D ≤ ℵ_ 2) :
    ∃ a : H, ∀ x, mem x a ↔ ∃ i, f i = x := by
  let g (i) := (f i).val
  have h : InH (ZFSet.range g) := by
    have le := ZFSet.lift_card_range_le (f := g)
    simp only [Cardinal.lift_id] at le
    refine ZFSet.hereditarily_iff.mpr ⟨le.trans s, ?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hx
    exact (f i).property
  refine ⟨⟨_,h⟩, ?_⟩
  intro x
  simp only [mem, ZFSet.mem_range, g, Subtype.ext_iff]

theorem ext {x y : H} (h : ∀ z, mem z x ↔ mem z y) : x = y := by
  apply Subtype.ext
  apply ZFSet.ext
  exact fun z => ⟨fun hx => (h ⟨z,x.property.mem hx⟩).mp hx,
    fun hy => (h ⟨z,y.property.mem hy⟩).mpr hy⟩

theorem duo_eq {a b x y : H} (p : Duo mem a x y) (q : Duo mem b x y) : a = b := by
  have iff (w) (h : Duo mem w x y) (z) : mem z w ↔ z = x ∨ z = y := by
    refine ⟨h.2.2 z, ?_⟩
    rintro (rfl | rfl)
    · exact h.1
    · exact h.2.1
  exact ext fun z => (iff _ p z).trans (iff _ q z).symm

theorem pair_eq {p x y : H} (h : Pair mem p x y) : p = pair x y := by
  obtain ⟨⟨u,hu,du⟩,⟨v,hv,dv⟩,rest⟩ := h
  have a := duo_eq du (duo_valid x x)
  have b := duo_eq dv (duo_valid x y)
  subst u v
  apply duo_eq _ (duo_valid _ _)
  exact ⟨hu,hv,fun z hz => (rest z hz).imp
    (fun d => duo_eq d (duo_valid _ _)) (fun d => duo_eq d (duo_valid _ _))⟩

theorem pair_val (x y : H) : (pair x y).val = ZFSet.pair x.val y.val := by
  have eq : ({x.val,x.val} : ZFSet) = {x.val} := ZFSet.ext fun _ => by simp
  change ({{x.val,x.val},{x.val,y.val}} : ZFSet) = _
  rw [eq]
  rfl

theorem pair_inj {x y v w : H} (h : pair x y = pair v w) : x = v ∧ y = w := by
  have eq := congrArg Subtype.val h
  rw [pair_val,pair_val] at eq
  exact (ZFSet.pair_inj.mp eq).imp Subtype.ext Subtype.ext

theorem inj_iff (a b : H) : (∃ f, Inj mem a b f) ↔ a.val.card ≤ b.val.card := by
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

theorem list_iff (a b : H) : (∃ l, ListOf mem a b l) ↔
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

theorem aleph12 : (ℵ₁ : Cardinal.{0}) < ℵ_ 2 :=
  aleph_lt_aleph.mpr (by exact one_lt_two)

noncomputable def O := ord ω (card_omega0.le.trans (aleph0_le_aleph _))
noncomputable def M := ord (ℵ₁ : Cardinal.{0}).ord ((card_ord _).le.trans aleph12.le)
noncomputable def K := ord (ℵ_ 2 : Cardinal.{0}).ord (card_ord _).le
noncomputable def nat (n : ℕ) := ord (n : Ordinal.{0})
  ((Ordinal.card_le_card (natCast_lt_omega0 n).le).trans
    (card_omega0.le.trans (aleph0_le_aleph _)))

theorem nat_mem (n : ℕ) : mem (nat n) O := mem_ord.mpr (natCast_lt_omega0 n)

theorem mem_O {x : H} (hx : mem x O) : ∃ n, nat n = x := by
  obtain ⟨a,h,rfl⟩ := member_ord hx
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp h
  exact ⟨n,rfl⟩

theorem not_limit_nat (n : ℕ) : ¬ Limit mem (nat n) := by
  rintro ⟨⟨x,hx⟩,h⟩
  cases n with
  | zero =>
    obtain ⟨a,ha,_⟩ := member_ord hx
    simp at ha
  | succ n =>
    have hlt : (n : Ordinal.{0}) < ↑n.succ := by rw [Nat.cast_succ, ← Order.succ_eq_add_one]; exact Order.lt_succ _
    obtain ⟨y,hy,hy'⟩ := h (nat n) (mem_ord.mpr hlt)
    obtain ⟨a,ha,rfl⟩ := member_ord hy
    rw [Nat.cast_succ, ← Order.succ_eq_add_one,Order.lt_succ_iff] at ha
    exact (mem_ord.mp hy').not_ge ha

theorem omega_valid : Omega mem O := by
  refine ⟨ord_valid, ⟨⟨_, nat_mem 0⟩, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨n,rfl⟩ := mem_O hx
    exact ⟨_,nat_mem n.succ,mem_ord.mpr (by rw [Nat.cast_succ, ← Order.succ_eq_add_one]; exact Order.lt_succ _)⟩
  · intro x hx
    obtain ⟨n,rfl⟩ := mem_O hx
    exact not_limit_nat n

theorem ordinal_rep {x : H} (hx : Checks.Ord mem x) :
    ∃ a : Ordinal.{0}, ∃ s, x = ord a s := by
  have eq := ((ordinal_iff _).mp hx).toZFSet_rank_eq
  refine ⟨x.val.rank, ?_, Subtype.ext eq.symm⟩
  rw [← card_toZFSet, eq]
  exact small x

theorem omega_eq {x : H} (hx : Omega mem x) : x = O := by
  obtain ⟨a,ha,rfl⟩ := ordinal_rep hx.1
  rcases lt_trichotomy a ω with h|h|h
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp h
    exact (not_limit_nat n hx.2.1).elim
  · subst a
    rfl
  · exact (hx.2.2 O (mem_ord.mpr h) omega_valid.2.1).elim

theorem card_ord_val (a : Ordinal.{0}) (s) : (ord a s).val.card = a.card := card_toZFSet _

theorem next_card {a : Ordinal.{0}} {s} {b : H} :
    ((∃ l, ListOf mem (ord a s) b l) ∧ ¬ ∃ f, Inj mem (ord a s) b f) ↔
      a = (Order.succ b.val.card).ord := by
  rw [list_iff, inj_iff, card_ord_val]
  constructor
  · rintro ⟨all,no⟩
    refine le_antisymm (le_of_not_gt (fun gt => ?_)) (ord_le.mpr
      (Order.succ_le_iff.mpr (not_le.mp no)))
    let h := (Ordinal.card_le_card gt.le).trans s
    have bad := all (ord _ h) (mem_ord.mpr gt)
    rw [card_ord_val, card_ord] at bad
    exact (Order.lt_succ _).not_ge bad
  · rintro rfl
    refine ⟨?_, by rw [card_ord]; exact (Order.lt_succ _).not_ge⟩
    intro x hx
    obtain ⟨c,lt,rfl⟩ := member_ord hx
    rw [card_ord_val]
    exact Order.lt_succ_iff.mp (lt_ord.mp lt)

theorem card_O : O.val.card = ℵ₀ := (card_toZFSet _).trans card_omega0
theorem card_M : M.val.card = ℵ₁ := (card_toZFSet _).trans (card_ord _)
theorem card_K : K.val.card = ℵ_ 2 := (card_toZFSet _).trans (card_ord _)

theorem succ_one : Order.succ (ℵ₁ : Cardinal.{0}) = ℵ_ 2 := by
  rw [succ_aleph, one_add_one_eq_two]

theorem genuine : ∃ l t, Outer.Genuine mem O M K l t := by
  obtain ⟨⟨l,hl⟩,no⟩ : (∃ l, ListOf mem M O l) ∧ ¬ ∃ f, Inj mem M O f :=
    next_card.mpr (by rw [card_O, succ_aleph0])
  obtain ⟨⟨t,ht⟩,no'⟩ : (∃ t, ListOf mem K M t) ∧ ¬ ∃ f, Inj mem K M f :=
    next_card.mpr (by rw [card_M, succ_one])
  exact ⟨l,t,⟨omega_valid, ord_valid, ord_valid,
    mem_ord.mpr (omega0_lt_ord.mpr aleph0_lt_aleph_one),
    mem_ord.mpr (ord_lt_ord.mpr aleph12), hl, ht⟩,
    fun f h => h.elim (fun h => no ⟨f,h⟩) (fun h => no' ⟨f,h⟩)⟩

theorem identifies {o m k l t : H} (h : Outer.Genuine mem o m k l t) :
    o = O ∧ m = M ∧ k = K := by
  obtain ⟨⟨ho,hm,hk,_,_,hl,ht⟩,no⟩ := h
  obtain rfl := omega_eq ho
  obtain ⟨a,s,rfl⟩ := ordinal_rep hm
  obtain ⟨b,u,rfl⟩ := ordinal_rep hk
  have ha := next_card.mp (show (∃ l, ListOf mem (ord a s) O l) ∧
      ¬ ∃ f, Inj mem (ord a s) O f from
    ⟨⟨l,hl⟩, fun ⟨f,hf⟩ => no f (Or.inl hf)⟩)
  rw [card_O, succ_aleph0] at ha
  subst a
  have hb := next_card.mp (show (∃ t, ListOf mem (ord b u) M t) ∧
      ¬ ∃ f, Inj mem (ord b u) M f from
    ⟨⟨t,ht⟩, fun ⟨f,hf⟩ => no f (Or.inr hf)⟩)
  rw [card_M, succ_one] at hb
  subst b
  exact ⟨rfl,rfl,rfl⟩

theorem sigma_iff (F : Matrix Outer.Input) :
    (Outer.sigma F).holds mem ↔ Outer.Clauses F mem O M K := by
  rw [Outer.holds_iff]
  constructor
  · obtain ⟨l,t,h⟩ := genuine
    exact fun all => all _ _ _ _ _ h
  · intro c o m k l t h
    obtain ⟨rfl,rfl,rfl⟩ := identifies h
    exact c

theorem succ_two : Order.succ (ℵ_ 2 : Cardinal.{0}) = ℵ_ 3 := by
  rw [succ_aleph]
  rfl

theorem below_aleph3 (x : ZFSet.{0}) : SmallSet x ↔ x.card < ℵ_ 3 := by
  rw [← succ_two, Order.lt_succ_iff]

theorem subset_closed {x y : ZFSet.{0}} (h : x ⊆ y) (hy : InH y) : InH x :=
  ZFSet.hereditarily_iff.mpr ⟨(ZFSet.card_mono h).trans hy.self, fun _ hx => hy.mem (h hx)⟩

theorem lower (fresh : ∀ X, ∃ x, Checks.Subset mem x O ∧ ¬ mem x X) :
    ℵ_ 3 ≤ (𝔠 : Cardinal.{0}) := by
  rw [← succ_two, Order.succ_le_iff]
  by_contra! small
  have h : InH O.val.powerset := by
    apply ZFSet.hereditarily_iff.mpr
    constructor
    · unfold SmallSet
      rwa [ZFSet.card_powerset, card_O, two_power_aleph0]
    · exact fun _ hx => subset_closed (ZFSet.mem_powerset.mp hx) O.property
  obtain ⟨x,hx,no⟩ := fresh ⟨_,h⟩
  exact no (ZFSet.mem_powerset.mpr ((subset_iff _ _).mp hx))

abbrev RealInH := {x : H // Checks.Subset mem x O}
abbrev OrdInH := {x : H // Checks.Ord mem x}

theorem nat_inj : Function.Injective nat := by
  intro n m h
  have eq : (n : Ordinal.{0}).toZFSet = (m : Ordinal.{0}).toZFSet :=
    congrArg Subtype.val h
  exact Nat.cast_injective (R := Ordinal.{0}) (toZFSet_injective eq)

theorem real_exists (x : RealCode) : ∃ y : RealInH, ∀ n, mem (nat n) y.val ↔ n ∈ x := by
  obtain ⟨y,hy⟩ := collect (fun n : x => nat n.val) (mk_le_aleph0.trans (aleph0_le_aleph _))
  have sub : Checks.Subset mem y O := by
    intro a ha
    obtain ⟨i,rfl⟩ := (hy a).mp ha
    exact nat_mem _
  refine ⟨⟨y,sub⟩,fun n => (hy (nat n)).trans ?_⟩
  constructor
  · rintro ⟨i,eq⟩
    exact nat_inj eq ▸ i.property
  · exact fun hn => ⟨⟨n,hn⟩,rfl⟩

theorem real_embedding : Nonempty (RealCode ↪ RealInH) := by
  choose f hf using real_exists
  refine ⟨⟨f, ?_⟩⟩
  intro x y eq
  apply Set.ext
  intro n
  rw [← hf, ← hf, eq]

theorem ordinal_embedding : Nonempty (OrdInH ↪ Lambda) := by
  let r := (LT.lt : Lambda → Lambda → Prop)
  have lt (i : OrdInH) : i.val.val.rank < Ordinal.type r := by
    have h := (ordinal_iff _).mp i.property
    have sz := (below_aleph3 _).mp (small i.val)
    have eq : i.val.val.rank.card = i.val.val.card := by
      rw [← card_toZFSet, h.toZFSet_rank_eq]
    change i.val.val.rank < typeLT (ℵ_ 3 : Cardinal.{0}).ord.ToType
    rw [type_toType, lt_ord, eq]
    exact sz
  let f (i : OrdInH) := Ordinal.enum r ⟨i.val.val.rank, lt i⟩
  refine ⟨⟨f, ?_⟩⟩
  intro x y h
  have eq := congrArg Subtype.val ((Ordinal.enum r).injective h)
  exact Subtype.ext (Subtype.ext ((((ordinal_iff _).mp x.property).rank_inj
    ((ordinal_iff _).mp y.property)).mp eq))

/-- The continuum implication on H(ω₃) for *every* bounded graph
certificate. Existence of a forceable instance is a separate question. -/
theorem continuum (F : Matrix Outer.Input) (h : (Outer.sigma F).holds mem) :
    (2 ^ ℵ₀ : Cardinal.{0}) = ℵ_ 3 := by
  have c := (sigma_iff F).mp h
  obtain ⟨a⟩ := real_embedding
  obtain ⟨b⟩ := Outer.Clauses.embeds F mem c
  obtain ⟨d⟩ := ordinal_embedding
  have le : #RealCode ≤ #Lambda :=
    mk_le_of_injective (d.injective.comp (b.injective.comp a.injective))
  rw [show #RealCode = 𝔠 from mk_set_nat, show #Lambda = ℵ_ 3 from mk_ord_toType _] at le
  rw [two_power_aleph0]
  exact le_antisymm le (lower c.fresh)

/-- Equivalence with the usual definition by containment in a transitive
set of cardinality below ℵ₃. This avoids a rank cutoff. -/
theorem hereditary_iff (x : ZFSet.{0}) : InH x ↔
    ∃ t : ZFSet.{0}, t.IsTransitive ∧ x ⊆ t ∧ t.card < ℵ_ 3 := by
  constructor
  · induction x using ZFSet.inductionOn with
    | h x ih =>
      intro hx
      let a : H := ⟨x,hx⟩
      let f (i : Idx a) := (index a i).val.val
      have cov (i) : ∃ t : ZFSet.{0}, t.IsTransitive ∧ f i ⊆ t ∧ t.card < ℵ_ 3 :=
        ih _ (index a i).property (index a i).val.property
      choose t tr sub sz using cov
      let y := ZFSet.iUnion t
      have sy : y.card ≤ ℵ_ 2 := by
        have h := ZFSet.lift_card_iUnion_le_sum_card (f := t)
        rw [Cardinal.lift_id] at h
        refine h.trans ((sum_le_mk_mul_iSup _).trans ?_)
        exact (mul_le_mul' (show #(Idx a) ≤ ℵ_ 2 from hx.self)
          (ciSup_le' fun i => (below_aleph3 _).mpr (sz i))).trans_eq
            (mul_eq_self (aleph0_le_aleph _))
      refine ⟨x ∪ y, ?_, fun _ h => ZFSet.mem_union.mpr (Or.inl h), ?_⟩
      · intro u hu v hv
        apply ZFSet.mem_union.mpr
        right
        apply ZFSet.mem_iUnion.mpr
        rcases ZFSet.mem_union.mp hu with h|h
        · let e : El a := ⟨⟨u,hx.mem h⟩,h⟩
          obtain ⟨i,hi⟩ := (index a).surjective e
          have eq : f i = u := congrArg (fun w : El a => w.val.val) hi
          exact ⟨i,sub i (eq.symm ▸ hv)⟩
        · obtain ⟨i,hi⟩ := ZFSet.mem_iUnion.mp h
          exact ⟨i,tr i _ hi hv⟩
      · apply (below_aleph3 _).mp
        exact ZFSet.card_union_le.trans ((add_le_add hx.self sy).trans_eq
          (Cardinal.add_eq_self (aleph0_le_aleph _)))
  · rintro ⟨t,tr,sub,sz⟩
    induction x using ZFSet.inductionOn with
    | h x ih =>
      exact ZFSet.hereditarily_iff.mpr
        ⟨(ZFSet.card_mono sub).trans ((below_aleph3 _).mpr sz),
          fun u hu => ih _ hu (tr _ (sub hu))⟩

end Continuum.Hereditary
