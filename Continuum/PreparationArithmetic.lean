module

public import Continuum.Adjustment
public import Continuum.PreparationSize
public import Continuum.PreparationCoding

/-! # Surjections onto power sets in successive forcing steps -/

@[expose] public section
noncomputable section
namespace Continuum.Preparation
open Cardinal Set FiniteHeight
open FiniteHeight.Tower (inf regular)

variable {P : Type} [Preorder P] {κ μ ρ : Cardinal.{0}} {m i : ℕ}

/-- Every name is on the list locally below every condition. -/
def Enumerates (P : Type) [Preorder P] (κ μ : Cardinal.{0}) :=
  ∃ F : Index μ → Index κ → Value P, ∀ (X : Index κ → Value P) (p : P),
    ∃ q ≤ p, ∃ j, ∀ k, ∀ r ≤ q, (F j k).atCond r ↔ (X k).atCond r

theorem Enumerates.of_small {V : Type} (small : #V ≤ μ) (G : V → Index κ → Value P)
    (hit : ∀ (X : Index κ → Value P) (p : P),
      ∃ q ≤ p, ∃ j, ∀ k, ∀ r ≤ q, (G j k).atCond r ↔ (X k).atCond r) :
    Enumerates P κ μ := by
  obtain ⟨e⟩ := (le_def _ _).mp (small.trans_eq (mk_ord_toType _).symm)
  let F := Function.extend e G (fun _ _ => ⊥)
  refine ⟨F,fun X p => ?_⟩
  obtain ⟨q,l,j,m⟩ := hit X p
  have eq : F (e j) = G j := e.injective.extend_apply _ _ _
  exact ⟨q,l,e j,by rw [eq]; exact m⟩

theorem Enumerates.nice (size : #(Index κ → Value P) ≤ μ) : Enumerates P κ μ :=
  of_small size id fun X p => ⟨p,le_rfl,X,fun _ _ _ => Iff.rfl⟩

theorem Enumerates.keep (reg : RegularHeight ρ) (cl : ShortClosed ρ P)
    (lt : κ < ρ) (pow : 2 ^ κ = μ) : Enumerates P κ μ := by
  have size : #(Set (Index κ)) ≤ μ := by
    rw [mk_set,show #(Index κ) = κ from mk_ord_toType _,pow]
  apply of_small size (fun s k => Value.const P (k ∈ s))
  intro X p
  obtain ⟨q,l,s,h⟩ := decide_subset reg cl ((mk_ord_toType _).trans_lt lt) X p
  exact ⟨q,l,s,fun k r a => (h k r a).symm⟩

def Lower (i : ℕ) := ∀ j < i, 2 ^ base j = base (j+1)

theorem adjustment (i : ℕ) (arith : Lower i) :
    ShortClosed (base (i+1)) (Adjust (base i)) ∧
    ∀ j < i+1, Enumerates (Adjust (base i)) (base j) (base (j+1)) := by
  have cl := Adjust.closed (inf i)
  rw [succ] at cl
  refine ⟨cl,fun j l => ?_⟩
  rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|lt
  · rw [← succ]
    exact ⟨Adjust.bit,Adjust.onto (inf _)⟩
  · exact Enumerates.keep (regular i) cl (strict l) (arith j lt)

theorem base_regular (i : ℕ) : (base i).IsRegular := by
  cases i with
  | zero => rw [base0]; exact isRegular_aleph0
  | succ j => exact (regular j).reg

theorem power (i : ℕ) (h : Lower i) : ∀ κ < base i, base i ^ κ ≤ base i := by
  intro κ l
  cases i with
  | zero =>
    rw [base0] at l ⊢
    exact (le_powerlt _ l).trans_eq (powerlt_aleph0 le_rfl)
  | succ j =>
    have e := h j (Nat.lt_succ_self _)
    have k := Order.lt_succ_iff.mp (l.trans_eq (succ j).symm)
    apply (power_le_power_left (aleph0_pos.trans_le (inf _)).ne' k).trans
    rw [← e,← power_mul,mul_eq_self (inf _)]

theorem arithmetic (i : ℕ) (h : Lower (i+1)) :
    Sealing.Arithmetic (base i) (base (i+1)) :=
  ⟨base_regular _,succ _,power _ (fun j l => h j (Nat.lt_succ_of_lt l)),
    h _ (Nat.lt_succ_self _)⟩

theorem large_power (pow : 2 ^ base m = base (m+1)) :
    base (m+1) ^ base m = base (m+1) := by
  rw [← pow,← power_mul,mul_eq_self (inf _)]

theorem cc_of_knaster (inf : ℵ₀ ≤ ρ) (kn : PairKnaster ρ P) : ChainCondition ρ P := by
  intro f
  obtain ⟨t,sz,co⟩ := kn f (mk_ord_toType _).ge
  have infinite : t.Infinite := fun fin =>
    (lt_aleph0_iff_set_finite.mpr fin).not_ge (inf.trans sz)
  have nt := infinite.nontrivial
  obtain ⟨a,ha,b,hb,ne⟩ := nt
  exact ⟨a,b,ne,co _ ha _ hb⟩

/-- Arithmetic invariant (a) below the closure height and at K. -/
structure Keeps (m i : ℕ) (P : Type) [Preorder P] : Prop where
  closed : ShortClosed (base i) P
  cc : ChainCondition (base (i+1)) P
  size : DenseSize (base (m+1)) P
  low : ∀ j < i, Enumerates P (base j) (base (j+1))
  high : Enumerates P (base m) (base (m+1))

theorem keeps (le : i ≤ m) (reg : RegularHeight (base i)) (arith : Lower i)
    (top : 2 ^ base m = base (m+1)) (cl : ShortClosed (base i) P)
    (cc : ChainCondition (base (i+1)) P) (size : DenseSize (base (m+1)) P) :
    Keeps m i P := by
  have big : ChainCondition (base (m+1)) P := fun f =>
    cc.many f ((mono (Nat.succ_le_succ le)).trans_eq (mk_ord_toType _).symm)
  exact ⟨cl,cc,size,fun j l => Enumerates.keep reg cl (strict l) (arith _ l),
    Enumerates.nice (names (inf _) (succ _) (large_power top) big size)⟩

end Continuum.Preparation
end
