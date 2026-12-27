import SingularLower
namespace SingularProduct
open Continuum Cardinal Set
open Continuum.FiniteHeight (base)
variable {T : Trees} {n : ℕ}

theorem earlySize {μ : Cardinal.{0}} {F : ℕ → Type} (inf : ℵ₀ ≤ μ)
    (size : ∀ j < n, #(F j) ≤ μ) : #(Early F n) ≤ μ := by
  rw [mk_pi]
  apply (prod_le_prod (fun i : Fin n => #(F i.val)) (fun _ => μ)
    fun i => size i.val i.isLt).trans
  rw [prod_const',mk_fintype]
  exact power_nat_le inf

theorem tiny {P : Type} [Preorder P] {μ ρ : Cardinal.{0}} (_inf : ℵ₀ ≤ μ)
    (eq : Order.succ μ = ρ) (size : #P ≤ μ) : ChainCondition ρ P := by
  intro p
  by_cases h : Function.Injective p
  · have s := (mk_ord_toType ρ).ge.trans ((mk_le_of_injective h).trans size)
    exact ((Order.lt_succ μ).not_ge (eq.le.trans s)).elim
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,k,ne⟩ := h
  exact ⟨i,j,ne,_,le_rfl,k.le⟩

abbrev Rows (T : Trees) := Row T (fun _ => univ)

theorem earlyCC (h : Arithmetic) (g : Forest T) (n : ℕ) :
    ChainCondition (ht n) (Early (Rows T) (n+1)) := by
  intro p
  have big : width n < #(univ : Set (Index (ht n))) := by
    rw [mk_univ,mk_ord_toType]
    exact FiniteHeight.strict (show 2*n+1 < 2*n+2 by omega)
  let short (i : Index (ht n)) : Early (Rows T) n := fun j => p i j.castSucc
  have cap := earlySize (widthInf n).le (smaller T (fun _ => univ) h g n)
  obtain ⟨u,_,large,same⟩ := Delta.thin (widthInf n).le univ big short cap
  have row : ChainCondition (ht n) (Rows T n) :=
    LevelTree.Product.cc (heightReg n) (roots h n _) (FiniteHeight.succ _) (g.independent n)
  obtain ⟨i,j,ne,v,l,k⟩ := row.many (fun i : u => p i.val (Fin.last n))
    ((FiniteHeight.succ (2*n+1)).ge.trans (Order.succ_le_iff.mpr large))
  have c (m : Fin (n+1)) : Compatible (p i.val m) (p j.val m) := by
    induction m using Fin.lastCases with
    | last => exact ⟨v,l,k⟩
    | cast m => exact ⟨_,le_rfl,(congrFun (same _ i.property _ j.property) m).le⟩
  choose x a b using c
  exact ⟨i.val,j.val,fun e => ne (Subtype.ext e),x,a,b⟩

theorem finiteRegular (h : Arithmetic) (g : Forest T) (j : ℕ) :
    RegularIn (base (j+1)) (Visible T) := by
  apply regularDown (showPart T) (ontoPart T)
  have inf (i) : ℵ₀ ≤ base i := aleph0_le_aleph _
  have reg (i) : RegularHeight (base (i+1)) := by
    rw [← FiniteHeight.succ]
    exact ⟨isRegular_succ (inf i),(inf i).trans_lt (Order.lt_succ _)⟩
  have kn (i) : PairKnaster (base (i+1)) (Cohen Bits Bool) := by
    cases i with
    | zero =>
      rw [← FiniteHeight.succ,FiniteHeight.base0,succ_aleph0]
      exact Cohen.pairKnaster
    | succ i =>
      rw [← FiniteHeight.succ (i+1),← FiniteHeight.succ i]
      apply cohenKnaster (isRegular_succ (inf i))
      apply Delta.successor_roots (inf i)
      rw [FiniteHeight.succ,← h,← Cardinal.power_mul,mul_eq_self (inf i)]
  have cl (i m) (le : i+1 ≤ 2*m+1) : ShortClosed (base (i+1)) (Rows T m) := by
    intro a f dec
    apply LevelTree.Product.lower (heightReg m) (fun k _ => g.closed m k) f
      ((Index.small a).trans_le (FiniteHeight.mono le)) dec.directed_ge (inf _)
  let n := j / 2
  have parity : j = 2*n ∨ j = 2*n+1 := by unfold n; omega
  rcases parity with e|e
  · rw [e]
    apply separate (n := n) (inf _) (FiniteHeight.succ _) (reg _)
    · apply PairKnaster.product_cc (kn _)
      apply tiny (inf _) (FiniteHeight.succ _)
      apply earlySize (inf _)
      intro m l
      exact (localSize (widthInf m).le (h (2*m+1)) (g.size m)).trans
        (FiniteHeight.mono (show 2*m+2 ≤ 2*n by omega))
    · exact fun m l => cl _ _ (by omega)
  · rw [e]
    apply separate (n := n+1) (inf _) (FiniteHeight.succ _) (reg _)
    · exact PairKnaster.product_cc (kn _) (earlyCC h g n)
    · exact fun m l => cl _ _ (by omega)
end SingularProduct
