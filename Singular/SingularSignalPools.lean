import SingularSignalReduce
import Continuum.ExactAdjustment
import Continuum.LiteralDomains
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Prescription
open Continuum Cardinal Value Set Preparation Preparation.Batch
open BooleanTest StationaryName Iteration.Prescribe
open Preparation.Batch.Arrays
local notation "height" => Continuum.Preparation.Batch.height
local notation "Ix" => Continuum.Index
variable {P R V I J X Y : Type} [Preorder P] [Preorder R] {p q : P}
    {ρ : Projection R P} {m : ℕ}
    {ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁}

theorem second (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) : height 2 = ℵ_ 2 := by
  change Order.succ (2 ^ ℵ₀) = ℵ_ 2
  rw [ch,Size.succ_one]

theorem vertices (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) : #Vertices ≤ ℵ_ 2 := by
  unfold Vertices
  rw [second ch,Arrays.first_card]
  exact Size.prod ((mk_ord_toType _).le.trans Size.aleph12) (mk_ord_toType _).le

theorem collect (cl : ShortClosed ℵ₁ P) : CollectsAt ℵ₀ P := by
  classical
  intro I sz s p
  let E (i : I) (q : P) := (∃ t ∈ s i, q ≤ t) ∨ ∀ r ≤ q, r ∉ s i
  obtain ⟨q,l,e⟩ := together
    (show RegularHeight ℵ₁ from ⟨isRegular_aleph_one,aleph0_lt_aleph_one⟩)
    cl (sz.trans_lt aleph0_lt_aleph_one) p E (by
      intro i t _
      by_cases h : ∃ r ≤ t, r ∈ s i
      · obtain ⟨r,b,c⟩ := h
        exact ⟨r,b,.inl ⟨r,c,le_rfl⟩⟩
      exact ⟨t,le_rfl,.inr fun r b c => h ⟨r,b,c⟩⟩)
    (by
      rintro i t r b (⟨x,y,z⟩|u)
      · exact .inl ⟨x,y,b.trans z⟩
      exact .inr fun v k => u v (k.trans b))
  have h (i : I) : ∃ t : Set P, t ⊆ s i ∧ #t ≤ ℵ₀ ∧
      ∀ r ≤ q, r ∈ s i → ∃ u ∈ t, Compatible r u := by
    rcases e i with ⟨x,u,w⟩|b
    · exact ⟨{x},singleton_subset_iff.mpr u,le_aleph0_iff_set_countable.mpr
        (countable_singleton _),fun r g _ => ⟨x,rfl,r,le_rfl,g.trans w⟩⟩
    exact ⟨∅,empty_subset _,le_aleph0_iff_set_countable.mpr countable_empty,
      fun r k m => (b r k m).elim⟩
  choose t u v w using h
  exact ⟨q,l,t,u,v,w⟩

theorem pools (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (cl : ShortClosed ℵ₁ P)
    (cc : ChainCondition (Order.succ ℵ₁) P) :
    NoLists P ∧ CountPool P ∧ Arrays.Wide P := by
  have c : AntichainBound ℵ₁ P := fun _ g => Order.lt_succ_iff.mp (cc.thin g)
  refine ⟨NoLists.of_closed (by rw [Arrays.first_card]; exact cl),
    Pools.at_height (fun j l => by obtain rfl := Nat.eq_zero_of_le_zero l; exact collect cl),
    Pools.at_height ?_⟩
  intro j l
  rcases l.eq_or_lt with rfl|h
  · change CollectsAt (2 ^ ℵ₀) P
    rw [ch]
    exact c.collects.here aleph0_lt_aleph_one.le
  obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
  exact collect cl

end Singular.Signal.Prescription
end
