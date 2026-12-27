import SingularSignalMerge
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal
open Continuum Cardinal Value Set
local notation "Ix" => Continuum.Index
variable {P R I : Type} [Preorder P] [Preorder R] {π : Projection R P}
    {r : R} {p : P} {ρ : Cardinal.{0}}

local notation "H₁" => Continuum.Index ℵ₁

open BooleanTest (lit)
variable {L : (Fin 4 → I) → ℕ → Value P}

namespace Board
variable {p q r : Board L} {x y : I} {a b : H₁}

variable {X Y : Type}

abbrev Few (X : Type) := {s : Set X // s.Countable}

theorem times (inf : ℵ₀ ≤ ρ) (x : #X ≤ ρ) (y : #Y ≤ ρ) : #(X × Y) ≤ ρ := by
  rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact (mul_le_mul' x y).trans_eq (mul_eq_self inf)

theorem few (inf : ℵ₀ ≤ ρ) (cap : ρ ^ ℵ₀ ≤ ρ) (sz : #X ≤ ρ) : #(Few X) ≤ ρ := by
  classical
  have h (s : Few X) : ∃ f : ℕ → Option X, ∀ x, x ∈ s.val ↔ ∃ n, f n = some x := by
    have : Countable s.val := s.property.to_subtype
    obtain ⟨g,t⟩ := exists_surjective_nat (Option s.val)
    refine ⟨fun n => (g n).map Subtype.val,?_⟩
    intro x
    constructor
    · intro v
      obtain ⟨n,r⟩ := t (some ⟨x,v⟩)
      exact ⟨n,by simp [r]⟩
    rintro ⟨n,e⟩
    change (g n).map Subtype.val = some x at e
    cases k : g n with
    | none => rw [k] at e; contradiction
    | some y =>
      rw [k] at e
      exact (Option.some.inj e : y.val = x) ▸ y.property
  choose f g using h
  have inj : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    ext x
    rw [g a,g b,e]
  refine (mk_le_of_injective inj).trans ?_
  rw [mk_arrow,Cardinal.lift_id,Cardinal.lift_id,mk_nat,mk_option]
  exact (power_le_power_right ((add_le_add_left sz 1).trans_eq (add_one_eq inf))).trans cap

abbrev Almost (z : X) := {f : H₁ → X // {a | f a ≠ z}.Countable}

theorem smallAlmost (z : X) (cap : (ℵ₁ : Cardinal.{0}) ^ ℵ₀ ≤ ℵ₁)
    (sz : #X ≤ ℵ₁) : #(Almost z) ≤ ℵ₁ := by
  let f (t : Almost z) : Few (H₁ × X) :=
    ⟨(fun i => (i,t.val i)) '' {a | t.val a ≠ z},t.property.image _⟩
  have eq {t u : Almost z} (e : f t = f u) (i : H₁) (k : t.val i ≠ z) :
      t.val i = u.val i := by
    have d : (i,t.val i) ∈ (f u).val := e ▸
      (show (i,t.val i) ∈ (f t).val from ⟨i,k,rfl⟩)
    obtain ⟨j,_,w⟩ := d
    obtain ⟨rfl,m⟩ := Prod.mk.inj w
    exact m.symm
  have inj : Function.Injective f := by
    intro t u e
    apply Subtype.ext
    funext i
    by_cases h : t.val i = z
    · by_cases k : u.val i = z
      · exact h.trans k.symm
      exact (eq e.symm i k).symm
    exact eq e i h
  exact (mk_le_of_injective inj).trans (few aleph0_lt_aleph_one.le cap
    (times aleph0_lt_aleph_one.le (mk_ord_toType _).le sz))

abbrev Track := Almost (0 : ℕ)
abbrev ChartBits := Almost (fun _ _ => false : Row)
def walk (p : Board L) (x : I) : Track :=
  ⟨p.node x,p.short.mono fun a k => by
    by_contra no
    exact k (p.empty x a (.inr no))⟩

def chart (p : Board L) : ChartBits :=
  ⟨p.bits,p.short.mono fun a k => by
    by_contra no
    exact k (p.off a no)⟩

abbrev Pattern := Few H₁ × ChartBits × Few Track
def code (p : Board L) : Pattern :=
  (⟨p.d,p.short⟩,p.chart,⟨p.walk '' p.s,p.tiny.image _⟩)

theorem capCH (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) : (ℵ₁ : Cardinal.{0}) ^ ℵ₀ ≤ ℵ₁ :=
  by rw [← ch,← power_mul,mul_eq_self le_rfl]

theorem rowBound (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) : #Row ≤ ℵ₁ := by
  unfold Row
  rw [mk_arrow,Cardinal.lift_id,Cardinal.lift_id,mk_arrow,Cardinal.lift_id,Cardinal.lift_id,
    mk_nat]
  have e : #Bool = 2 := by simp
  rw [e,ch]
  exact (power_le_power_left (aleph_pos _).ne' mk_le_aleph0).trans (capCH ch)

theorem tracks (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) : #Track ≤ ℵ₁ :=
  smallAlmost _ (capCH ch) (mk_nat.le.trans aleph0_lt_aleph_one.le)

theorem patterns (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) : #Pattern ≤ ℵ₁ :=
  times aleph0_lt_aleph_one.le (few aleph0_lt_aleph_one.le (capCH ch) (mk_ord_toType _).le)
    (times aleph0_lt_aleph_one.le (smallAlmost _ (capCH ch) (rowBound ch))
      (few aleph0_lt_aleph_one.le (capCH ch) (tracks ch)))

end Board
end Singular.Signal
end
