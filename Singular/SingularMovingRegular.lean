import SingularMovingForest
/-! Preservation in the total forcing above the size of its first factor. -/
namespace SingularProduct.Moving
open Continuum Cardinal Set
variable {κ ρ : Cardinal.{0}} {S : Scale κ} {J : ℕ → Type}
    {T : ∀ n, J n → LevelTree (S.height n)} (B : ∀ n, Set (J n))
    {Q X : Type} [Preorder Q]

theorem earlyCC (h : Arithmetic κ) (g : Forest S T) (n : ℕ) :
    ChainCondition (S.height n) (Early (Row S T B) (n+1)) := by
  intro p
  have big : S.width n < #(univ : Set (Index (S.height n))) := by
    rw [mk_univ,mk_ord_toType]
    exact Order.lt_succ _
  let short (i : Index (S.height n)) : Early (Row S T B) n := fun j => p i j.castSucc
  have cap := earlySize (S.wide n).le (smaller B h g n)
  obtain ⟨u,_,large,same⟩ := Delta.thin (S.wide n).le univ big short cap
  have row : ChainCondition (S.height n) (Row S T B n) :=
    LevelTree.Product.cc (S.reg n) (roots h (S.inf n) (S.lt n) _) rfl (g.independent n)
  obtain ⟨i,j,ne,v,l,k⟩ := row.many (fun i : u => p i.val (Fin.last n))
    (Order.succ_le_iff.mpr large)
  have c (m : Fin (n+1)) : Compatible (p i.val m) (p j.val m) := by
    induction m using Fin.lastCases with
    | last => exact ⟨v,l,k⟩
    | cast m => exact ⟨_,le_rfl,(congrFun (same _ i.property _ j.property) m).le⟩
  choose x a b using c
  exact ⟨i.val,j.val,fun e => ne (Subtype.ext e),x,a,b⟩


theorem tinyHead (reg : RegularHeight ρ) (sm : #Q < ρ) (X : Type)
    {R : Type} [Preorder R] (sz : #R < ρ) :
    ChainCondition ρ ((Q × Cohen X Bool) × R) :=
  flipCC (PairKnaster.product_cc (shortKnaster reg sz)
    (PairKnaster.product_cc (shortKnaster reg sm) (cohenCC reg X)))

theorem belowRegular (h : Arithmetic κ) (g : Forest S T)
    (reg : RegularHeight ρ) (sm : #Q < ρ) (l : ρ < κ) (X : Type) :
    RegularIn ρ (Outer S T B Q X) := by
  classical
  have ex : ∃ n, ρ ≤ S.width n := (S.reaches ρ l).imp fun _ k => k.le
  let cut := Nat.find ex
  have bound : ρ ≤ S.width cut := Nat.find_spec ex
  have before (j : ℕ) (d : j < cut) : S.height j ≤ ρ :=
    Order.succ_le_iff.mpr (lt_of_not_ge (Nat.find_min ex d))
  apply separateReg (n := cut) reg _ (fun j k =>
    short B g j (bound.trans (S.increasing.monotone k)))
  generalize cut = m at before ⊢
  cases m with
  | zero =>
    apply tinyHead reg sm
    exact (earlySize le_rfl fun j k => (Nat.not_lt_zero j k).elim).trans_lt reg.unct
  | succ n =>
    rcases (before n (Nat.lt_succ_self n)).eq_or_lt with e|d
    · subst ρ
      exact PairKnaster.product_cc
        (knaster h (S.inf n) (S.lt n) (Order.lt_succ_iff.mp sm) X) (earlyCC B h g n)
    · apply tinyHead reg sm
      exact (earlySize (S.htInf n) fun j k =>
        (rowSize B h g j).trans (S.heightMono (Nat.le_of_lt_succ k))).trans_lt d

omit [Preorder Q] in
theorem extras (inf : ℵ₀ ≤ κ) (sq : #Q ≤ κ) (sx : #X ≤ κ) :
    #(Q × Cohen X Bool) ≤ κ := by
  classical
  have z : #(Cohen X Bool) ≤ κ := by
    refine (mk_le_of_injective Cohen.describe_injective).trans ?_
    refine (mk_le_of_surjective List.toFinset_surjective).trans ?_
    apply (mk_list_le_max _).trans
    apply max_le inf
    rw [mk_prod,lift_id,lift_id]
    exact (mul_le_mul' sx (mk_le_aleph0.trans inf)).trans_eq (mul_eq_self inf)
  rw [mk_prod,lift_id,lift_id]
  exact (mul_le_mul' sq z).trans_eq (mul_eq_self inf)

theorem size (h : Arithmetic κ) (g : Forest S T) (sq : #Q ≤ κ) (sx : #X ≤ κ) :
    #(Outer S T B Q X) ≤ Order.succ κ := by
  have inf := S.infκ
  have kSucc := Order.le_succ κ
  have prod : #(Full (Row S T B)) ≤ Order.succ κ := by
    rw [mk_pi]
    apply (prod_le_prod _ (fun _ => 2^κ) (fun n => ?_)).trans
    · rw [prod_const',mk_nat,← Cardinal.power_mul,mul_eq_left inf inf aleph0_pos.ne',h _ inf le_rfl]
    · rw [h _ inf le_rfl]
      exact (rowSize B h g n).trans ((S.below n).le.trans kSucc)
  rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact (mul_le_mul' prod ((extras inf sq sx).trans kSucc)).trans_eq (mul_eq_self (inf.trans kSucc))

theorem aboveQ (h : Arithmetic κ) (g : Forest S T) (sq : #Q ≤ κ) (sx : #X ≤ κ)
    (reg : RegularHeight ρ) (sm : #Q < ρ) :
    RegularIn ρ (Outer S T B Q X) := by
  rcases lt_trichotomy (Order.succ κ) ρ with l | e | s
  · exact larger reg ((size B h g sq sx).trans_lt l)
  · subst ρ
    exact withSmall (ladder B h g) (extras S.infκ sq sx)
  apply belowRegular B h g reg sm
  apply lt_of_le_of_ne (Order.lt_succ_iff.mp s)
  rintro rfl
  exact S.singular.cof_ord_lt.ne reg.reg.cof_ord

end SingularProduct.Moving
