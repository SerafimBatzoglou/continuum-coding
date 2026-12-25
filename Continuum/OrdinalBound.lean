module

public import Continuum.Labels

/-!
# Uniqueness of a coded ordinal over a common projection

Two possibly different forcing orders map to the same small order.
Their names for the enumerating isomorphisms need not descend. We compare
the ordinals directly by matching individual natural numbers below
compatible projections. This avoids a separate descent claim for names.
-/

@[expose] public section
namespace Continuum
open Ordinal Set Test

variable {P R S : Type} [Preorder P] [Preorder R] [Preorder S]

structure Projection (P S : Type) [Preorder P] [Preorder S] where
  proj : P → S
  mono : Monotone proj
  lift : ∀ p s, s ≤ proj p → ∃ u ≤ p, proj u ≤ s

/-- Truth of each bit is preserved on stronger conditions. -/
structure Bits (S : Type) [Preorder S] where
  bit : ℕ → S → Prop
  stable : ∀ n s t, t ≤ s → bit n s → bit n t

namespace Bits
variable {π : Projection P S} {ρ : Projection R S} {r : Bits S}
    {i j : Mu} {p : P} {q : R}

/-- Local decisions about a name for an order isomorphism onto the
even-bit domain. These consequences of being a code suffice for uniqueness.
In particular we never assume all decisions occur at a single condition. -/
structure Enumeration (r : Bits S) (π : Projection P S) (p : P) (i : Mu) where
  value : Domain i → ℕ → P → Prop
  stable : ∀ x n u v, v ≤ u → value x n u → value x n v
  total : ∀ u ≤ p, ∀ x, ∃ v ≤ u, ∃ n, value x n v
  inside : ∀ u ≤ p, ∀ x n, value x n u → r.bit (2*n) (π.proj u)
  onto : ∀ u ≤ p, ∀ n, r.bit (2*n) (π.proj u) → ∃ v ≤ u, ∃ x, value x n v
  order : ∀ u ≤ p, ∀ x y m n, value x m u → value y n u →
    (r.bit (2 * Cantor.pair m n + 1) (π.proj u) ↔ x < y)

namespace Enumeration
variable (a : Enumeration r π p i) (b : Enumeration r ρ q j)

def Match (x : Domain i) (y : Domain j) : Prop :=
  ∃ u ≤ p, ∃ v ≤ q, ∃ n, a.value x n u ∧ b.value y n v ∧ ρ.proj v ≤ π.proj u

/-- Match a given position, retaining any previously matched data. -/
theorem extend {u : P} {v : R} (hu : u ≤ p) (hv : v ≤ q)
    (co : Compatible (π.proj u) (ρ.proj v)) (x : Domain i) :
    ∃ u' ≤ u, ∃ v' ≤ v, ∃ y n,
      a.value x n u' ∧ b.value y n v' ∧ ρ.proj v' ≤ π.proj u' := by
  obtain ⟨s, su, sv⟩ := co
  obtain ⟨u₀, u₀u, sub⟩ := π.lift _ _ su
  obtain ⟨u', uu, n, val⟩ := a.total _ (u₀u.trans hu) x
  have le := uu.trans u₀u
  have dom := a.inside _ (le.trans hu) x n val
  obtain ⟨v₀, v₀v, sub'⟩ := ρ.lift v _ ((π.mono uu).trans (sub.trans sv))
  obtain ⟨v', vv, y, val'⟩ := b.onto _ (v₀v.trans hv) n (r.stable _ _ _ sub' dom)
  exact ⟨u', le, v', vv.trans v₀v, y, n, val, val', (ρ.mono vv).trans sub'⟩

theorem back {x : Domain i} {y : Domain j} (h : a.Match b x y) :
    ∀ x' < x, ∃ y' < y, a.Match b x' y' := by
  obtain ⟨u, hu, v, hv, n, old, old', sub⟩ := h
  intro x' hx'
  obtain ⟨u', uu, v', vv, y', m, val, val', sub'⟩ :=
    a.extend b hu hv ⟨_, sub, le_rfl⟩ x'
  have bit := (a.order _ (uu.trans hu) _ _ _ _ val (a.stable _ _ _ _ uu old)).mpr hx'
  have lt := (b.order _ (vv.trans hv) _ _ _ _ val' (b.stable _ _ _ _ vv old')).mp
    (r.stable _ _ _ sub' bit)
  exact ⟨y', lt, u', uu.trans hu, v', vv.trans hv, m, val, val', sub'⟩

theorem rank_le (x : Domain i) (y : Domain j) (h : a.Match b x y) :
    typein (LT.lt : Domain i → _ → Prop) x ≤ typein (LT.lt : Domain j → _ → Prop) y := by
  induction x using (wellFounded_lt (α := Domain i)).induction generalizing y with
  | h x ih =>
    apply le_of_forall_lt
    intro α lt
    obtain ⟨x', rfl⟩ := typein_surj _ (lt.trans (typein_lt_type _ x))
    have ltx := (typein_lt_typein _).mp lt
    obtain ⟨y', lty, k⟩ := a.back b h _ ltx
    exact (ih x' ltx y' k).trans_lt ((typein_lt_typein _).mpr lty)

include a b

theorem type_le (co : Compatible (π.proj p) (ρ.proj q)) :
    typeLT (Domain i) ≤ typeLT (Domain j) := by
  apply le_of_forall_lt
  intro α h
  obtain ⟨x,rfl⟩ := typein_surj _ h
  obtain ⟨u, hu, v, hv, y, n, ax, by', le⟩ := a.extend b le_rfl le_rfl co x
  exact (a.rank_le b x y ⟨u, hu, v, hv, n, ax, by', le⟩).trans_lt (typein_lt_type _ _)

theorem unique (co : Compatible (π.proj p) (ρ.proj q)) : i = j := by
  have eq := le_antisymm (a.type_le b co) (b.type_le a (by
    obtain ⟨s, h, k⟩ := co
    exact ⟨s,k,h⟩))
  unfold Domain at eq
  rw [type_toType, type_toType] at eq
  exact typein_injective (LT.lt : Mu → Mu → Prop) eq

end Enumeration
end Bits

theorem bound_mu {s : Set Mu} (small : s.Countable) : ∃ δ : Mu, ∀ ν ∈ s, ν < δ := by
  have ncf : ¬ IsCofinal s := by
    intro h
    have le := (Order.cof_le h).trans (Cardinal.mk_le_aleph0_iff.mpr small.to_subtype)
    unfold Mu at le
    rw [Ordinal.cof_toType, Cardinal.isRegular_aleph_one.cof_ord] at le
    exact Cardinal.aleph0_lt_aleph_one.not_ge le
  unfold IsCofinal at ncf
  push Not at ncf
  exact ncf

namespace Bits

/-- All possible values across all orders projecting here. -/
def possible (r : Bits S) (i : Mu) : Prop :=
  ∃ (P : Type) (_ : Preorder P) (π : Projection P S) (p : P), Nonempty (Enumeration r π p i)

theorem countable_values [Countable S] (r : Bits S) : {i | r.possible i}.Countable := by
  let T := {i | r.possible i}
  have ex (i : T) : ∃ s : S, ∃ (P : Type) (_ : Preorder P) (π : Projection P S) (p : P),
      π.proj p = s ∧ Nonempty (Enumeration r π p i.val) := by
    obtain ⟨R, inst, ρ, q, ⟨b⟩⟩ := i.property
    exact ⟨ρ.proj q, R, inst, ρ, q, rfl, ⟨b⟩⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro i k eq
    obtain ⟨P, inst, π, p, hp, ⟨a⟩⟩ := hf i
    obtain ⟨R, inst', ρ, q, hq, ⟨b⟩⟩ := hf k
    exact Subtype.ext (a.unique b ⟨_, (hp.trans (eq.trans hq.symm)).ge, le_rfl⟩)
  exact countable_coe_iff.mp inj.countable


/-- The same positive bound works over every projected order, irrespective
of where the order-isomorphism name is defined. -/
theorem uniform_bound [Countable S] (r : Bits S) :
    ∃ δ : Mu, Labels.zero < δ ∧ ∀ (P : Type) [Preorder P] (π : Projection P S)
      (p : P) (i : Mu), Enumeration r π p i → i < δ := by
  obtain ⟨δ, h⟩ := bound_mu (r.countable_values.insert Labels.zero)
  exact ⟨δ, h _ (mem_insert _ _), fun P inst π p i a =>
    h i (Or.inr (show r.possible i from ⟨P, inst, π, p, ⟨a⟩⟩))⟩

/-- The forcing reading of infinitely many common ones in a column. -/
def common (a b c : Bits S) : Bits S where
  bit m p := ∀ k : ℕ, ∀ q ≤ p, ∃ u ≤ q, ∃ n ≥ k,
    a.bit (Cantor.pair m n) u ∧ b.bit (Cantor.pair m n) u ∧ c.bit (Cantor.pair m n) u
  stable _ _ _ le h k q sub := h k q (sub.trans le)

theorem common_regular (a b c : Bits S) (m : ℕ) (s : S)
    (dense : ∀ t ≤ s, ∃ u ≤ t, (common a b c).bit m u) : (common a b c).bit m s := by
  intro k t le
  obtain ⟨u, hu, hit⟩ := dense t le
  obtain ⟨v, hv, h⟩ := hit k u le_rfl
  exact ⟨v, hv.trans hu, h⟩

def along (a : Bits S) (π : Projection P S) : Bits P where
  bit m p := a.bit m (π.proj p)
  stable m _ _ le := a.stable m _ _ (π.mono le)

/-- Exact projection of all finite common-one decisions suffices for B.
The lifting property used here attains each specified extension exactly. -/
theorem common_along (a b c : Bits S) (π : Projection P S)
    (exact_lift : ∀ p s, s ≤ π.proj p → ∃ u ≤ p, π.proj u = s)
    (m : ℕ) (p : P) :
    (common (a.along π) (b.along π) (c.along π)).bit m p ↔
      (common a b c).bit m (π.proj p) := by
  constructor
  · intro h k s le
    obtain ⟨q, hq, eq⟩ := exact_lift _ _ le
    obtain ⟨u, hu, n, hn, hit⟩ := h k q hq
    exact ⟨_, (π.mono hu).trans_eq eq, n, hn, hit⟩
  · intro h k q le
    obtain ⟨t, sub, n, hn, ha, hb, hc⟩ := h k _ (π.mono le)
    obtain ⟨u, hu, htu⟩ := π.lift _ _ sub
    exact ⟨u, hu, n, hn, a.stable _ _ _ htu ha, b.stable _ _ _ htu hb, c.stable _ _ _ htu hc⟩

end Bits
end Continuum
