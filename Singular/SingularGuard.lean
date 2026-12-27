import SingularHeight
/-! A bounded challenge with no sequence parameter.  The challenged set
    consists precisely of the finite alephs when no escape is possible. -/
namespace Singular
open Cardinal Ordinal Continuum Continuum.Language Continuum.Language.Checks
open FiniteHeight (base)
noncomputable def level (n : ℕ) :=
  ord (base n).ord ((card_ord _).le.trans (aleph_le_aleph.mpr (natCast_lt_omega0 n).le))

theorem level_card (n : ℕ) : (level n).val.card = base n :=
  (ord_card _ _).trans (card_ord _)
theorem level_zero : level 0 = zero := by
  apply Subtype.ext
  exact congrArg (fun c : Cardinal.{0} => c.ord.toZFSet) FiniteHeight.base0

theorem ladder (x : V) : mem x top ↔ ∃ n, mem x (level n) := by
  constructor
  · intro hx
    obtain ⟨a,lt,rfl⟩ := member_ord hx
    have h := lt_ord.mp lt
    rw [show K = _ from aleph_limit isSuccLimit_omega0,lt_ciSup_iff' Cardinal.bddAbove_of_small] at h
    obtain ⟨⟨i,hi⟩,h⟩ := h
    obtain ⟨n,rfl⟩ := lt_omega0.mp hi
    exact ⟨n,mem_ord.mpr (lt_ord.mpr h)⟩
  · rintro ⟨n,h⟩
    exact (ZFSet.isOrdinal_toZFSet K.ord).isTransitive (level n).val
      (show mem (level n) top from mem_ord.mpr (ord_lt_ord.mpr (aleph_lt_aleph.mpr (natCast_lt_omega0 n)))) h

def Step {M : Type 1} (r : M → M → Prop) (u a b : M) : Prop :=
  r a b ∧ ∃ l, r l u ∧ ListOf r b a l
def Guard {M : Type 1} (r : M → M → Prop) (o s k u : M) : Prop :=
  Omega r o ∧ r o s ∧
  (∀ a, r a s → Ord r a ∧ Checks.Subset r a k ∧
    (a = o ∨ ∃ b, r b s ∧ Step r u b a) ∧
    ∃ b, r b s ∧ Step r u a b) ∧
  ∀ x, r x k → ∃ a, r a s ∧ r x a

def Escape {M : Type 1} (r : M → M → Prop) (s f : M) : Prop :=
  ∃ a, r a s ∧ ∃ b, r b s ∧ r a b ∧ Inj r b a f

theorem valid : ∃ s u, Guard mem zero s top u ∧ ∀ f, ¬Escape mem s f := by
  have cap : #ℕ ≤ K := by rw [mk_nat]; exact aleph0_le_aleph _
  obtain ⟨s,hs⟩ := collect level cap
  have localList (i : ℕ) : ∃ l, ListOf mem (level (i+1)) (level i) l := by
    apply (list_iff _ _).mpr
    intro x hx
    obtain ⟨a,lt,rfl⟩ := member_ord hx
    rw [ord_card,level_card]
    have h : a.card < base (i+1) := lt_ord.mp lt
    rw [← FiniteHeight.succ] at h
    exact Order.lt_succ_iff.mp h
  choose lists hl using localList
  obtain ⟨u,hu⟩ := collect lists cap
  have inside (i) := (hs _).mpr ⟨i,rfl⟩
  have step (i) : Step mem u (level i) (level (i+1)) :=
    ⟨mem_ord.mpr (ord_lt_ord.mpr (FiniteHeight.strict (Nat.lt_succ_self i))),
      lists i,(hu _).mpr ⟨i,rfl⟩,hl i⟩
  refine ⟨s,u,⟨(omega_iff _).mpr rfl,(hs _).mpr ⟨0,level_zero⟩,?_,?_⟩,?_⟩
  · intro a ha
    obtain ⟨i,rfl⟩ := (hs _).mp ha
    refine ⟨ord_valid,fun x hx => (ladder x).mpr ⟨i,hx⟩,?_,_,inside (i+1),step i⟩
    cases i with
    | zero => exact Or.inl level_zero
    | succ j => exact Or.inr ⟨_,inside j,step j⟩
  · intro x hx
    obtain ⟨i,h⟩ := (ladder x).mp hx
    exact ⟨_,inside i,h⟩
  · rintro f ⟨a,ha,b,hb,lt,inj⟩
    obtain ⟨i,rfl⟩ := (hs _).mp ha
    obtain ⟨j,rfl⟩ := (hs _).mp hb
    have le := (inj_iff _ _).mp ⟨_,inj⟩
    rw [level_card,level_card] at le
    exact (ord_lt_ord.mp (mem_ord.mp lt)).not_ge le

theorem identify {o s k u} (g : Guard mem o s k u) (no : ∀ f, ¬Escape mem s f) :
    o = zero ∧ k = top := by
  obtain ⟨ho,start,steps,all⟩ := g
  have hz := (omega_iff _).mp ho
  subst o
  have advance {n : ℕ} {b} (ha : mem (level n) s) (hb : mem b s)
      (h : Step mem u (level n) b) : b = level (n+1) := by
    obtain ⟨lt,l,_,list⟩ := h
    have neg : ¬ ∃ f, Inj mem b (level n) f := fun ⟨f,hf⟩ =>
      no f ⟨_,ha,_,hb,lt,hf⟩
    have bound := (list_iff _ _).mp ⟨_,list⟩
    obtain ⟨c,hc,rfl⟩ := ordinal_rep (steps _ hb).1
    rw [inj_iff,ord_card,level_card] at neg
    rw [level_card] at bound
    have eq : c = (base (n+1)).ord := by
      rw [← FiniteHeight.succ]
      apply le_antisymm
      · by_contra! gt
        have fail := bound (ord _ ((Ordinal.card_le_card gt.le).trans hc)) (mem_ord.mpr gt)
        rw [ord_card,card_ord] at fail
        exact (Order.lt_succ _).not_ge fail
      · exact ord_le.mpr (Order.succ_le_iff.mpr (not_le.mp neg))
    exact Subtype.ext (congrArg Ordinal.toZFSet eq)
  have contain (i : ℕ) : mem (level i) s := by
    induction i with
    | zero => rwa [level_zero]
    | succ i ih =>
      obtain ⟨b,hb,h⟩ := (steps _ ih).2.2.2
      rwa [← advance ih hb h]
  have only (a : V) (ha : mem a s) : ∃ i, level i = a := by
    obtain ⟨a,pa⟩ := a
    induction a using ZFSet.inductionOn with
    | _ a ih =>
      rcases (steps _ ha).2.2.1 with hz | ⟨b,hb,h⟩
      · exact ⟨0,level_zero.trans hz.symm⟩
      obtain ⟨i,e⟩ := ih b.val h.1 b.property hb
      change level i = b at e
      subst b
      exact ⟨i+1,(advance hb ha h).symm⟩
  refine ⟨rfl,ext fun x => ?_⟩
  rw [ladder]
  constructor
  · intro hx
    obtain ⟨a,ha,h⟩ := all _ hx
    obtain ⟨i,rfl⟩ := only _ ha
    exact ⟨i,h⟩
  · rintro ⟨i,h⟩
    exact (steps _ (contain i)).2.1 x h
end Singular
