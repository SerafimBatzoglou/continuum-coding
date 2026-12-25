module

public import Continuum.TableChain
public import Continuum.CountableForcing
public import Continuum.NiceNames

/-! # Preserving a chain condition by Knaster or by closure -/

@[expose] public section
namespace Continuum
open Cardinal Set
variable {ρ τ : Cardinal.{0}} {P R : Type} [Preorder P] [Preorder R]

def ChainCondition (ρ : Cardinal.{0}) (P : Type) [Preorder P] : Prop :=
  ∀ p : Index ρ → P, ∃ i j, i ≠ j ∧ Compatible (p i) (p j)

def PairKnaster (ρ : Cardinal.{0}) (P : Type) [Preorder P] : Prop :=
  ∀ {I : Type} (p : I → P), ρ ≤ #I →
    ∃ t : Set I, ρ ≤ #t ∧ ∀ i ∈ t, ∀ j ∈ t, Compatible (p i) (p j)

def ShortClosed (ρ : Cardinal.{0}) (P : Type) [Preorder P] : Prop :=
  ∀ (i : Index ρ) (p : Iio i → P), Antitone p → ∃ q, ∀ j, q ≤ p j

theorem ChainCondition.many (cc : ChainCondition ρ P) {I : Type} (p : I → P)
    (big : ρ ≤ #I) : ∃ i j, i ≠ j ∧ Compatible (p i) (p j) := by
  obtain ⟨e⟩ := (le_def _ _).mp ((mk_ord_toType _).le.trans big)
  obtain ⟨i,j,ne,h⟩ := cc (p ∘ e)
  exact ⟨e i,e j,e.injective.ne ne,h⟩

theorem ChainCondition.ccc_iff : ChainCondition ℵ₁ P ↔ CCC P := by
  constructor
  · intro cc t anti
    rw [← countable_coe_iff,← mk_le_aleph0_iff,← lt_aleph_one_iff]
    by_contra! big
    obtain ⟨i,j,ne,h⟩ := cc.many (fun x : t => x.val) big
    exact anti i.property j.property (fun e => ne (Subtype.ext e)) h
  · intro ccc p
    by_contra! no
    have anti : (range p).Pairwise Incompatible := by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
      exact no i j (fun e => ne (congrArg p e))
    have inj : Function.Injective p := by
      intro i j eq
      by_contra ne
      exact no i j ne ⟨_,le_rfl,eq.le⟩
    have le := mk_le_aleph0_iff.mpr (ccc _ anti).to_subtype
    rw [← mk_congr (Equiv.ofInjective p inj),show #(Index ℵ₁) = ℵ₁ from mk_ord_toType _] at le
    exact aleph0_lt_aleph_one.not_ge le

theorem PairKnaster.prod (h : PairKnaster ρ P) (k : PairKnaster ρ R) :
    PairKnaster ρ (P × R) := by
  intro I p big
  obtain ⟨s,hs,u⟩ := h (fun i => (p i).1) big
  obtain ⟨t,ht,v⟩ := k (fun i : s => (p i.val).2) hs
  refine ⟨Subtype.val '' t,by rwa [mk_image_eq Subtype.val_injective],?_⟩
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  obtain ⟨x,hx,hx'⟩ := u _ i.property _ j.property
  obtain ⟨y,hy,hy'⟩ := v i hi j hj
  exact ⟨(x,y),⟨hx,hy⟩,⟨hx',hy'⟩⟩

theorem PairKnaster.product_cc (h : PairKnaster ρ P) (cc : ChainCondition ρ R) :
    ChainCondition ρ (P × R) := by
  intro p
  obtain ⟨t,ht,u⟩ := h (fun i => (p i).1) (mk_ord_toType _).ge
  obtain ⟨i,j,ne,y,hy,hy'⟩ := cc.many (fun i : t => (p i.val).2) ht
  obtain ⟨x,hx,hx'⟩ := u _ i.property _ j.property
  exact ⟨i.val,j.val,fun e => ne (Subtype.ext e),(x,y),⟨hx,hy⟩,⟨hx',hy'⟩⟩

theorem A.pairKnaster {X : Type} (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    PairKnaster (ℵ_ 2) (A X) := by
  rw [← succ_mu]
  intro I p big
  obtain ⟨t,sz,h⟩ := A.knaster ch p (Order.succ_le_iff.mp big)
  exact ⟨t,Order.succ_le_iff.mpr sz,h⟩

theorem A.shortClosed {X : Type} : ShortClosed ℵ₁ (A X) := by
  intro i p dec
  let _ : Countable ↥(Iio i) := mu_initial i
  have pair (j k) : Compatible (p j) (p k) := by
    obtain ⟨n,u,v⟩ := dec.directed_ge j k
    exact ⟨p n,u,v⟩
  obtain ⟨r,h,_⟩ := A.amalgamate p pair
  exact ⟨r,h⟩

theorem Q.pairKnaster {V : Type} {L : Set V → RealCode} : PairKnaster ℵ₁ (Q L) := by
  rw [← succ_aleph0]
  intro I p big
  obtain ⟨t,sz,h⟩ := Q.knaster p (Order.succ_le_iff.mp big)
  exact ⟨t,Order.succ_le_iff.mpr sz,h⟩

theorem Cohen.pairKnaster {V X : Type} [Countable X] : PairKnaster ℵ₁ (Cohen V X) := by
  rw [← succ_aleph0]
  intro I q big
  obtain ⟨r,s,sys,hs⟩ := Delta.large_system isRegular_aleph0 Delta.finite_roots
    (fun i => (q i).supp) (Order.succ_le_iff.mp big)
      fun i => lt_aleph0_iff_set_finite.mpr (q i).fin
  obtain ⟨i⟩ := mk_ne_zero_iff.mp (aleph0_pos.trans hs).ne'
  let _ := ((q i.val).fin.subset (sys.1 _ i.property)).to_subtype
  obtain ⟨t,sub,ht,eq⟩ := Delta.thin le_rfl s hs
    (fun j => fun v : r => (q j).val v.val) mk_le_aleph0
  refine ⟨t,Order.succ_le_iff.mpr ht,?_⟩
  intro j hj k hk
  by_cases e : j = k
  · subst k
    exact ⟨_,le_rfl,le_rfl⟩
  apply compat
  intro v hv
  have hr := sys.2 j (sub hj) k (sub hk) e hv
  exact congrFun (eq j hj k hk) ⟨v,hr⟩

theorem Table.Cond.pairKnaster {d : Table.Address ρ → Bool}
    (inf : ℵ₀ ≤ τ) (pow : 2 ^ τ = Order.succ τ) (eq : Order.succ τ = ρ) :
    PairKnaster (Order.succ ρ) (Table.Cond d) := by
  intro I p big
  obtain ⟨t,sz,h⟩ := successor_knaster inf pow eq p (Order.succ_le_iff.mp big)
  exact ⟨t,Order.succ_le_iff.mpr sz,h⟩

theorem Table.Cond.shortClosed {d : Table.Address ρ → Bool} (reg : RegularHeight ρ) :
    ShortClosed ρ (Table.Cond d) :=
  fun i p dec => lower p dec.directed_ge reg (Index.small i)

/-- Recursively meet ρ dense requirements with a descending sequence.
Only the proper initial segments need lower bounds. -/
theorem ShortClosed.sequence (cl : ShortClosed ρ P) (p₀ : P)
    (E : Index ρ → P → Prop) (dense : ∀ i p, p ≤ p₀ → ∃ q ≤ p, E i q) :
    ∃ p : Index ρ → P, Antitone p ∧ ∀ i, p i ≤ p₀ ∧ E i (p i) := by
  classical
  let Good (i : Index ρ) (x : Iio i → P) := Antitone x ∧ ∀ j, x j ≤ p₀
  have lower (i : Index ρ) (x : Iio i → P) :
      ∃ r ≤ p₀, Good i x → ∀ j, r ≤ x j := by
    by_cases h : Good i x ∧ Nonempty ↥(Iio i)
    · obtain ⟨r,hr⟩ := cl i x h.1.1
      obtain ⟨j⟩ := h.2
      exact ⟨r,(hr j).trans (h.1.2 _),fun _ => hr⟩
    · exact ⟨p₀,le_rfl,fun g j => (h ⟨g,⟨j⟩⟩).elim⟩
  have step (i : Index ρ) (x : Iio i → P) :
      ∃ q ≤ p₀, E i q ∧ (Good i x → ∀ j, q ≤ x j) := by
    obtain ⟨r,le,h⟩ := lower i x
    obtain ⟨q,l,d⟩ := dense i r le
    exact ⟨q,l.trans le,d,fun g j => l.trans (h g j)⟩
  choose nextP le meets desc using step
  let p := wellFounded_lt.fix (C := fun _ : Index ρ => P)
    (fun i x => nextP i (fun j => x j.val j.property))
  have eq (i) : p i = nextP i (fun j => p j.val) := WellFounded.fix_eq _ _ _
  have hp (i) : p i ≤ p₀ ∧ E i (p i) := by
    rw [eq]
    exact ⟨le _ _,meets _ _⟩
  have below (i) : ∀ j, j < i → p i ≤ p j := by
    induction i using WellFounded.induction (wellFounded_lt (α := Index ρ)) with
    | h i ih =>
      have good : Good i (fun j => p j.val) := by
        refine ⟨?_,fun j => (hp _).1⟩
        intro j k jk
        rcases jk.eq_or_lt with rfl|lt
        · exact le_rfl
        · exact ih k.val k.property _ lt
      intro j lt
      rw [eq i]
      exact desc i _ good ⟨j,lt⟩
  refine ⟨p,?_,hp⟩
  intro i j hij
  rcases hij.eq_or_lt with rfl|lt
  · exact le_rfl
  · exact below _ _ lt

structure AntichainDecisions (ρ : Cardinal.{0}) (p₀ : P) (R : Type) [Preorder R] where
  D : Index ρ → R → P → Prop
  dense : ∀ i p, p ≤ p₀ → ∃ q ≤ p, ∃ r, D i r q
  conflict : ∀ {i j x y p q}, i ≠ j → D i x p → D j y q →
    Compatible p q → Incompatible x y

namespace AntichainDecisions
variable {p₀ : P}

theorem product (B : AntichainDecisions ρ p₀ R) (cc : ChainCondition ρ (P × R)) :
    False := by
  choose p _ r h using fun i => B.dense i p₀ le_rfl
  obtain ⟨i,j,ne,z,a,b⟩ := cc fun i => (p i,r i)
  exact B.conflict ne (h i) (h j) ⟨z.1,a.1,b.1⟩ ⟨z.2,a.2,b.2⟩

theorem knaster (B : AntichainDecisions ρ p₀ R) (kn : PairKnaster ρ P)
    (cc : ChainCondition ρ R) : False :=
  B.product (kn.product_cc cc)

theorem closed (B : AntichainDecisions ρ p₀ R) (cl : ShortClosed ρ P)
    (cc : ChainCondition ρ R) : False := by
  obtain ⟨p,dec,dp⟩ := cl.sequence p₀ (fun i q => ∃ r, B.D i r q) B.dense
  choose r h using fun i => (dp i).2
  obtain ⟨i,j,ne,c⟩ := cc r
  obtain ⟨k,a,b⟩ := dec.directed_ge i j
  exact B.conflict ne (h i) (h j) ⟨p k,a,b⟩ c

end AntichainDecisions
end Continuum
