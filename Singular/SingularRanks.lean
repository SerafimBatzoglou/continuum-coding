import SingularGenerate
/-! One max-then-lexicographic order serves both addresses and the enumeration
of constructible values at an arbitrary infinite initial ordinal. -/
noncomputable section
namespace Singular.Ranks
open Continuum Cardinal Ordinal Godel
abbrev I (μ : Cardinal.{0}) := Continuum.Index μ
abbrev Four (μ : Cardinal.{0}) := I μ × I μ × I μ × I μ

variable {μ : Cardinal.{0}} (inf : ℵ₀ ≤ μ)
def quad : Packing.Block μ (Four μ) :=
  let c := Packing.coord inf
  c.pair (c.pair (c.pair c))

theorem onto : Function.Surjective (quad inf).rank := by
  intro i
  have bound : μ.ord ≤ Ordinal.type (quad inf).earlier := by
    rw [ord_le,card_type]
    simp only [Four,I,Continuum.Index,mk_prod,Cardinal.lift_id,mk_ord_toType,mul_eq_self inf,le_refl]
  obtain ⟨z,h⟩ := typein_surj _ ((Continuum.Index.rank_lt i).trans_le bound)
  exact ⟨z,Continuum.Index.rank_inj (((quad inf).rank_eq z).trans h)⟩

def parse (i : I μ) := (onto inf i).choose
theorem parse_eq (i : I μ) : (quad inf).rank (parse inf i) = i := (onto inf i).choose_spec
theorem parse_rank (q : Four μ) : parse inf ((quad inf).rank q) = q :=
  (quad inf).rank.injective (parse_eq ..)

theorem strict {q s : Four μ} :
    (quad inf).rank q < (quad inf).rank s ↔ (quad inf).earlier q s := by
  rw [← Continuum.Index.rank_lt_rank,Packing.Block.rank_eq,Packing.Block.rank_eq,
    Ordinal.typein_lt_typein]

theorem peak_le (q : Four μ) : (quad inf).peak q ≤ (quad inf).rank q := by
  suffices ∀ a : I μ, ∀ r : Four μ, (quad inf).peak r = a → a ≤ (quad inf).rank r from
    this _ q rfl
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro r e
    by_contra! l
    let b := (quad inf).rank r
    have h : (quad inf).peak (b,b,b,b) = b := by
      change max b (max b (max b b)) = b
      simp
    have k := ih b l _ h
    exact k.not_gt ((strict inf).mpr (((quad inf).earlier_iff ..).mpr
      (.inl (by rw [h,e]; exact l))))

include inf in
theorem larger (x : I μ) : ∃ y : I μ, x < y := by
  have h : Order.succ (Continuum.Index.rank x) < μ.ord :=
    (isSuccLimit_ord inf).succ_lt (Continuum.Index.rank_lt _)
  refine ⟨Continuum.Index.ofOrd _ h,?_⟩
  rw [← Continuum.Index.rank_lt_rank,Continuum.Index.rank_ofOrd]
  exact Order.lt_succ _

def pt (i : I μ) := (Continuum.Index.rank i).toZFSet
theorem pt_lt {i j : I μ} : pt i ∈ pt j ↔ i < j :=
  toZFSet_mem_toZFSet_iff.trans Continuum.Index.rank_lt_rank
theorem pt_in (i : I μ) : pt i ∈ μ.ord.toZFSet :=
  toZFSet_mem_toZFSet_iff.mpr (Continuum.Index.rank_lt i)
theorem pt_onto {z : Z} (m : z ∈ μ.ord.toZFSet) : ∃ i : I μ, pt i = z := by
  obtain ⟨a,l,rfl⟩ := mem_toZFSet_iff.mp m
  exact ⟨Continuum.Index.ofOrd _ l,by simp [pt]⟩
theorem pt_inj : Function.Injective (pt (μ := μ)) :=
  fun _ _ e => Continuum.Index.rank_inj (toZFSet_injective e)

theorem pt_nat (n : ℕ) : pt (Packing.nat inf n) = (n : Ordinal.{0}).toZFSet := by
  simp [pt,Packing.nat]

end Singular.Ranks
end
