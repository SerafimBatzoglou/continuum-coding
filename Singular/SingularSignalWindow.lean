import SingularSignalFusion
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal
open Continuum Cardinal Value Set
local notation "Ix" => Continuum.Index
variable {P R I : Type} [Preorder P] [Preorder R] {π : Projection R P}
    {r : R} {p : P} {ρ : Cardinal.{0}}

local notation "H₁" => Continuum.Index ℵ₁

theorem window : ∃ a : H₁, ∃ f : Iio a → ℕ, Monotone f ∧ Function.Surjective f := by
  let a := Continuum.Index.ofOrd (ℵ₀).ord (ord_strictMono aleph0_lt_aleph_one)
  have eq : Continuum.Index.rank a = Ordinal.omega0 := (Continuum.Index.rank_ofOrd _).trans ord_aleph0
  have h (i : Iio a) := Ordinal.lt_omega0.mp
    ((Continuum.Index.rank_lt_rank.mpr (show i.val < a from i.property)).trans_eq eq)
  choose f g using h
  refine ⟨a,f,?_,?_⟩
  · intro i j e
    by_contra! k
    have z : Continuum.Index.rank j.val < Continuum.Index.rank i.val := by rw [g j,g i]; exact Nat.cast_lt.mpr k
    exact (Continuum.Index.rank_lt_rank.mp z).not_ge e
  intro n
  let b : H₁ := Continuum.Index.ofOrd n ((Ordinal.natCast_lt_omega0 n).trans
    (eq.symm.trans_lt (Continuum.Index.rank_lt a)))
  have e : Continuum.Index.rank b = (n : Ordinal.{0}) := Continuum.Index.rank_ofOrd _
  have l : b < a := Continuum.Index.rank_lt_rank.mp (by rw [eq,e]; exact Ordinal.natCast_lt_omega0 n)
  exact ⟨⟨b,l⟩,Nat.cast_injective (R := Ordinal.{0}) ((g ⟨b,l⟩).symm.trans e)⟩

theorem countLower (cl : ShortClosed ℵ₁ P) (g : ℕ → P) (h : Antitone g) :
    ∃ z, ∀ n, z ≤ g n := by
  obtain ⟨a,f,m,u⟩ := window
  obtain ⟨z,j⟩ := cl a (g ∘ f) (h.comp_monotone m)
  exact ⟨z,fun n => by obtain ⟨i,rfl⟩ := u n; exact j i⟩

theorem directedLower [Nonempty P] (cl : ShortClosed ℵ₁ P) : SingularProduct.Through ℵ₀ P := by
  intro J g sz dir
  classical
  cases isEmpty_or_nonempty J with
  | inl _ =>
    exact ⟨Classical.arbitrary P,fun i => isEmptyElim i⟩
  | inr _ =>
    have : Countable J := mk_le_aleph0_iff.mp sz
    obtain ⟨f,s⟩ := exists_surjective_nat J
    choose d l r using dir
    let w : ℕ → J := Nat.rec (f 0) (fun n j => d j (f n))
    have anti : Antitone (g ∘ w) := antitone_nat_of_succ_le fun n => l (w n) (f n)
    obtain ⟨z,u⟩ := countLower cl _ anti
    refine ⟨z,?_⟩
    intro j
    obtain ⟨n,rfl⟩ := s j
    exact (u (n+1)).trans (r (w n) (f n))

theorem keepLower (over : π.ClosedOver ℵ₁) (g : ℕ → R) (h : Antitone g)
    (b : ∀ n, p ≤ π.proj (g n)) : ∃ r, π.proj r ≤ p ∧ ∀ n, r ≤ g n := by
  obtain ⟨a,f,m,u⟩ := window
  obtain ⟨z,j,d⟩ := over a (g ∘ f) (h.comp_monotone m) p (fun i => b (f i))
  exact ⟨z,j,fun n => by obtain ⟨i,rfl⟩ := u n; exact d i⟩
end Singular.Signal
end
