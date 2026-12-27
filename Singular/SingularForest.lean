import SingularLimit
import SingularGuard
/-! Instantiation on actual small-support LevelTree products at the odd finite alephs. -/
namespace SingularProduct
open Cardinal Ordinal Set Continuum
open Continuum.FiniteHeight (base)
variable {θ ρ : Cardinal.{0}} {I : Type} {T : I → LevelTree ρ} {B : Set I}

theorem localSize (inf : ℵ₀ ≤ θ) (power : 2 ^ θ = ρ) (size : #I ≤ θ) :
    #(LevelTree.Product θ T B) ≤ ρ := by
  let f (p : LevelTree.Product θ T B) :=
    (p.supp,fun i => (p.val i).val)
  have inj : Function.Injective f := by
    rintro ⟨s,_,_,u⟩ ⟨t,_,_,v⟩ e
    have eq : s = t := congrArg Prod.fst e
    have h : u = v := funext fun i => LevelTree.Node.ext (congrFun (congrArg Prod.snd e) i)
    subst t v
    rfl
  have large : ℵ₀ ≤ ρ := inf.trans ((cantor θ).le.trans_eq power)
  apply (mk_le_of_injective inj).trans
  simp only [mk_prod,mk_set,mk_arrow,Cardinal.lift_id,show #(Index ρ) = ρ from mk_ord_toType _]
  have s : 2 ^ #I ≤ ρ := (power_le_power_left two_ne_zero size).trans_eq power
  have t : ρ ^ #I ≤ ρ := by
    apply (power_le_power_left (aleph0_pos.trans_le large).ne' size).trans
    rw [← power,← Cardinal.power_mul,mul_eq_self inf]
  exact (mul_le_mul' s t).trans_eq (mul_eq_self large)

theorem localClosed {ν : Cardinal.{0}} (lt : ν < θ) (reg : θ.IsRegular)
    (inf : ℵ₀ ≤ ρ) (cl : ∀ i ∈ B, LevelTree.NodeClosed θ (T i)) :
    Through ν (LevelTree.Product θ T B) :=
  fun f sz dir => LevelTree.Product.lower reg cl f (sz.trans_lt lt) dir inf

noncomputable abbrev width (n : ℕ) := base (2*n+1)
noncomputable abbrev ht (n : ℕ) := base (2*n+2)

theorem widthInf (n : ℕ) : ℵ₀ < width n :=
  FiniteHeight.base0 ▸ FiniteHeight.strict (show 0 < 2*n+1 by omega)

theorem heightReg (n : ℕ) : (width n).IsRegular := by
  unfold width
  rw [← FiniteHeight.succ]
  exact isRegular_succ (aleph0_le_aleph _)

theorem cofinal (a : Cardinal.{0}) (lt : a < Singular.K) : ∃ n, a < ht n := by
  rw [show Singular.K = _ from aleph_limit isSuccLimit_omega0,
    lt_ciSup_iff' Cardinal.bddAbove_of_small] at lt
  obtain ⟨⟨i,h⟩,lt⟩ := lt
  obtain ⟨n,rfl⟩ := lt_omega0.mp h
  exact ⟨n,lt.trans_le (FiniteHeight.mono (show n ≤ 2*n+2 by omega))⟩

variable {J : ℕ → Type} (trees : ∀ n, J n → LevelTree (ht n)) (active : ∀ n, Set (J n))
abbrev Row (n : ℕ) := LevelTree.Product (width n) (trees n) (active n)

theorem treeLadder (size : ∀ n, #(J n) ≤ width n) (pow : ∀ n, 2 ^ width n = ht n)
    (cl : ∀ n i, i ∈ active n → LevelTree.NodeClosed (width n) (trees n i)) :
    Ladder Singular.K ht (Row trees active) where
  inf := fun _ => aleph0_le_aleph _
  small := fun _ => aleph_lt_aleph.mpr (natCast_lt_omega0 _)
  cofinal := cofinal
  size n j l := (localSize (widthInf j).le (pow j) (size j)).trans
    (FiniteHeight.mono (show 2*j+2 ≤ 2*n+2 by omega))
  closed n j l := localClosed (FiniteHeight.strict (show 2*n+2 < 2*j+1 by omega))
    (heightReg j) (aleph0_le_aleph _) (cl j)
  count j := localClosed (widthInf j) (heightReg j) (aleph0_le_aleph _) (cl j)

theorem forestRegular (size : ∀ n, #(J n) ≤ width n) (pow : ∀ n, 2 ^ width n = ht n)
    (cl : ∀ n i, i ∈ active n → LevelTree.NodeClosed (width n) (trees n i)) :
    RegularIn (ℵ_ (ω + 1)) (Full (Row trees active)) := by
  rw [← succ_aleph]
  exact regular (treeLadder trees active size pow cl)

end SingularProduct
