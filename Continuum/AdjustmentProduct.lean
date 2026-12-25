import Continuum.ProductReading

/-! # A ground product of partial-function adjustments for a finite interval -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {m n : ℕ}

def width : ℕ → Cardinal.{0}
  | 0 => ℵ₀
  | i+1 => 2 ^ width i

def height : ℕ → Cardinal.{0}
  | 0 => ℵ₀
  | i+1 => Order.succ (width i)

theorem increasing : StrictMono width := strictMono_nat_of_lt_succ (fun i => cantor (width i))

theorem infinite (i : ℕ) : ℵ₀ ≤ width i := increasing.monotone (Nat.zero_le i)

theorem height_le (i : ℕ) : height i ≤ width i := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact Order.succ_le_iff.mpr (increasing (Nat.lt_succ_self _))

theorem height_reg (i : ℕ) : RegularHeight (height (i+1)) :=
  ⟨isRegular_succ (infinite i),(infinite i).trans_lt (Order.lt_succ _)⟩

theorem factor_size (i : ℕ) : #(Adjust (width i)) ≤ width (i+1) := by
  let T := Next (width i) × Set (Index (width i))
  let f : Adjust (width i) → {g : Set T // #g ≤ width i} :=
    fun p => ⟨p.graph,Order.lt_succ_iff.mp p.small⟩
  have inj : Function.Injective f := by
    rintro ⟨x,_,_⟩ ⟨y,_,_⟩ e
    have eq : x = y := congrArg Subtype.val e
    subst y
    rfl
  apply (mk_le_of_injective inj).trans
  apply bounded (infinite _)
  · rw [width,← Cardinal.power_mul,mul_eq_self (infinite _)]
  · apply Iteration.ListName.prod (infinite _) ((mk_ord_toType _).le.trans (height_le (i+1)))
    rw [mk_set,show #(Index (width i)) = width i from mk_ord_toType _]
    exact le_rfl

abbrev Forcing (n : ℕ) := (j : Fin n) → Adjust (width j.val)
abbrev First (n i : ℕ) := (j : {j : Fin n // j.val < i}) → Adjust (width j.val.val)
abbrev Tail (n i : ℕ) := (j : {j : Fin n // ¬ j.val < i}) → Adjust (width j.val.val)

def cut (n i : ℕ) : Forcing n ≃o First n i × Tail n i where
  toEquiv := Equiv.piEquivPiSubtypeProd (fun j : Fin n => j.val < i) _
  map_rel_iff' := by
    intro a b
    constructor
    · intro h j
      by_cases e : j.val < i
      · exact h.1 ⟨j,e⟩
      · exact h.2 ⟨j,e⟩
    · exact fun h => ⟨fun j => h _,fun j => h _⟩

theorem small_product [Fintype I] (j : I → ℕ) (lt : ∀ i, j i < m) :
    #((i : I) → Adjust (width (j i))) ≤ width m := by
  rw [mk_pi]
  apply (prod_le_prod _ (fun _ => width m) fun i =>
    (factor_size _).trans (increasing.monotone (lt i))).trans
  rw [prod_const',mk_fintype]
  exact power_nat_le (infinite _)

theorem small_first (n i : ℕ) : #(First n i) ≤ width i :=
  small_product _ fun j => j.property

theorem size (n : ℕ) : #(Forcing n) ≤ width n := small_product _ (fun j => j.isLt)



theorem shorter (h : ρ ≤ μ) (cl : ShortClosed μ P) : ShortClosed ρ P := by
  intro i f anti
  let b := Packing.lift h i
  have eq : Index.rank b = Index.rank i := Packing.lift_eq h i
  have lt (j : Set.Iio b) : Index.rank j.val < Index.rank i :=
    (Index.rank_lt_rank.mpr j.property).trans_eq eq
  let u : Set.Iio b → Set.Iio i := fun j =>
    ⟨Index.ofOrd _ ((lt j).trans (Index.rank_lt i)), Index.rank_lt_rank.mp
      (by rw [Index.rank_ofOrd]; exact lt j)⟩
  have mono : Monotone u := by
    intro a c l
    by_contra! d
    have h := Index.rank_lt_rank.mpr (show (u c).val < (u a).val from d)
    simp only [u,Index.rank_ofOrd,Index.rank_lt_rank] at h
    exact l.not_gt h
  obtain ⟨q,d⟩ := cl b (f ∘ u) (anti.comp_monotone mono)
  refine ⟨q,fun j => ?_⟩
  let x : Set.Iio b := ⟨Packing.lift h j.val,Index.rank_lt_rank.mp
    (by rw [Packing.lift_eq,eq]; exact Index.rank_lt_rank.mpr j.property)⟩
  have e : u x = j := Subtype.ext (Index.rank_inj (by simp [u,x]))
  exact (show q ≤ f (u x) from d x).trans (e ▸ le_rfl)

theorem tail_closed (n i : ℕ) : ShortClosed (height (i+1)) (Tail n i) := by
  intro a f anti
  have cl (j : {j : Fin n // ¬ j.val < i}) : ShortClosed (height (i+1))
      (Adjust (width j.val.val)) :=
    shorter (Order.succ_le_succ (increasing.monotone (le_of_not_gt j.property)))
      (Adjust.closed (infinite _))
  choose g low using fun j => cl j a (fun b => f b j) (fun _ _ e => anti e j)
  exact ⟨g,fun b j => low j b⟩

theorem heights_preserved (n i : ℕ) : Preserved (Forcing n) (height (i+1)) :=
  preserve (height_reg i) (tail_closed n i)
    ((small_first n i).trans_lt (Order.lt_succ _)) (cut n i).symm

end Continuum.Preparation.Batch
end
