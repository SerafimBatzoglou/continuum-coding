import SingularSignalMore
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

theorem fresh (cl : SingularProduct.Through ℵ₀ P) (p : Board L) :
    ∃ z ≤ p.base, ∃ f : I → ℕ, Set.InjOn f p.s ∧ ∃ t : Row,
      ∀ v : Fin 4 → I, (∀ i, v i ∈ p.s) → ∀ k,
        (lit (L v k) (t (f ∘ v) k)).atCond z := by
  classical
  have : Countable p.s := p.tiny.to_subtype
  have : Nonempty p.s := p.active.to_subtype
  obtain ⟨e⟩ : Nonempty (p.s ↪ ℕ) :=
    (le_def _ _).mp ((mk_le_aleph0_iff.mpr inferInstance).trans_eq mk_nat.symm)
  let f (i : I) := if h : i ∈ p.s then e ⟨i,h⟩ else 0
  have eq (x : I) (h : x ∈ p.s) : f x = e ⟨x,h⟩ := dite_eq_left h
  let u (v : (Fin 4 → p.s) × ℕ) := L (fun i => (v.1 i).val) v.2
  obtain ⟨z,b,g⟩ := SingularProduct.meet cl le_rfl mk_le_aleph0 p.base
    (fun v t => ∃ j, (lit (u v) j).atCond t)
    (fun _ q _ => SmallName.Compiled.lit_cases _ q)
    (fun _ _ _ l ⟨j,m⟩ => ⟨j,Value.down _ l m⟩)
  choose a d using g
  let inv := Function.invFun e
  refine ⟨z,b,f,?_,fun t k => a (inv ∘ t,k),?_⟩
  · intro x hx y hy j
    rw [eq x hx,eq y hy] at j
    exact congrArg Subtype.val (e.injective j)
  intro v hv k
  have ee : inv ∘ (f ∘ v) = (fun i => (⟨v i,hv i⟩ : p.s)) :=
    funext fun i => (congrArg inv (eq _ (hv i))).trans (Function.leftInverse_invFun e.injective _)
  change (lit (L v k) (a (inv ∘ (f ∘ v),k))).atCond z
  rw [ee]
  exact d (fun i => ⟨v i,hv i⟩,k)

theorem extend (cl : SingularProduct.Through ℵ₀ P) (p : Board L) (a : H₁) :
    ∃ q ≤ p, q.s = p.s ∧ a ∈ q.d ∧ ∀ b ∈ q.d, b ∉ p.d →
      Set.InjOn (fun i => q.node i b) q.s := by
  classical
  obtain ⟨z,l,f,e,t,w⟩ := fresh cl p
  let d := p.d ∪ Iic a
  have short : d.Countable := p.short.union (countable_coe_iff.mp
    (mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp
      (Continuum.Table.Cond.bound_rows ⟨isRegular_aleph_one,aleph0_lt_aleph_one⟩ a))))
  have low : IsLowerSet d := p.lower.union (IsLowerSet.Iic _)
  let m (x : I) (b : H₁) := if b ∈ p.d then p.node x b else f x
  let g (b : H₁) := if b ∈ p.d then p.bits b else t
  obtain ⟨q,c,j,h,u,v⟩ := assemble (L := L) z p.s d m g p.active p.tiny short low (by
    intro x b y r i _ k o oi
    by_cases s : i ∈ p.d
    · simp only [m,ite_eq_left s] at k
      simp only [m,ite_eq_left (p.lower oi s)]
      exact p.trace x b y r i s k o oi
    · simp only [m,ite_eq_right s] at k
      rw [e b r k])
  have more : p.s ⊆ q.s := j.ge
  have long : p.d ⊆ q.d := subset_union_left.trans h.ge
  have rule (x : I) (b : x ∈ p.s) (i : H₁) (r : i ∈ p.d) : q.node x i = p.node x i :=
    (u x b i (.inl r)).trans (ite_eq_left r)
  refine ⟨q,⟨c.le.trans l,more,long,rule,fun i r =>
    (v i (.inl r)).trans (ite_eq_left r),?_,?_⟩,j,h.symm ▸ (show a ∈ d from .inr self_mem_Iic),?_⟩
  · intro x b i r
    exact ⟨x,j ▸ b,rule x (j ▸ b) i r⟩
  · intro i r s y b k
    have ne : (fun o => q.node (y o) i) = f ∘ y :=
      funext fun o => (u _ (b o) _ (h ▸ r)).trans (ite_eq_right s)
    unfold atRow
    rw [ne,v i (h ▸ r),show g i = t from ite_eq_right s,c]
    exact w y b k
  · intro i r s x b y o m'
    have a' := j.le b
    have b' := j.le o
    change q.node x i = q.node y i at m'
    rw [u _ a' _ (h ▸ r),u _ b' _ (h ▸ r)] at m'
    simp only [m,ite_eq_right s] at m'
    exact e a' b' m'

end Board
end Singular.Signal
end
