import SingularSignalRead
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

open Board
open Iteration.Prescribe (compose)

abbrev Addresses := (H₁ × H₁ × ℕ × ℕ) ⊕ (H₁ × (Fin 4 → ℕ) × ℕ)

def key (L : Data I P) : Addresses → Value (Board L)
  | .inl (a,b,u,v) => edge (names L) a b u v
  | .inr (a,u,k) => mark L a u k

theorem addresses : #Addresses ≤ ℵ₁ := by
  rw [mk_sum,Cardinal.lift_id,Cardinal.lift_id]
  have i := aleph0_lt_aleph_one.le
  have h : #H₁ ≤ ℵ₁ := (mk_ord_toType _).le
  exact (add_le_add (times i h (times i h (mk_le_aleph0.trans i)))
    (times i h (mk_le_aleph0.trans i))).trans_eq (add_eq_self i)

def Exact (σ : Projection R (Board L)) :=
  (∀ x r, Branch σ (names L) (branchName σ (names L) x) r) ∧
  (∀ r f, Branch σ (names L) f r → ∃ s ≤ r, ∃! x, Identifies σ s f x) ∧
  (∀ (r : R) (f : Fin 4 → Path R) (v : Fin 4 → I),
    (∀ i, Identifies σ r (f i) (v i)) → ∀ k j,
      Eventually σ r f k j ↔ (lit (L v k) j).atCond (σ.proj r).base)

theorem exactAfter [Nonempty I] [Nonempty P] [Nonempty R] {S : Type} [Preorder S]
    (cl : ShortClosed ℵ₁ P) {σ : Projection R (Board L)} (over : σ.ClosedOver ℵ₁)
    {δ : Projection S R} (cc : δ.QuotientCC ℵ₁) : Exact (compose δ σ) := by
  have c : SingularProduct.Through ℵ₀ P := directedLower cl
  have t : Total (names L) := Board.total c
  refine ⟨named _ t,?_,fun _ _ _ h => reading c h⟩
  intro r f h
  have hu := through h
  have g : Through δ (moved σ (names L)) f r := hu
  obtain ⟨s,l,x,w⟩ := preserve cl over cc g
  have e : Through δ (moved σ (names L)) f s :=
    ⟨fun a u k => g.1 a u (k.trans l),fun a b m u k => g.2 a b m u (k.trans l)⟩
  have eq : Identifies (compose δ σ) s f x := equalPath (moveTotal σ t) e w
  exact ⟨s,l,x,eq,fun y j => identifiedUnique c j eq⟩

theorem result [Nonempty I] [Nonempty P] (L : Data I P)
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (inf : ℵ₁ ≤ ρ) (cap : ρ ^ ℵ₀ ≤ ρ) (idx : #I ≤ ρ) (sm : #P ≤ ρ)
    (cl : ShortClosed ℵ₁ P) (kn : PairKnaster (Order.succ ℵ₁) P) :
    Nonempty (Board L) ∧ #(Board L) ≤ ρ ∧ ShortClosed ℵ₁ (Board L) ∧
    PairKnaster (Order.succ ℵ₁) (Board L) ∧
    Function.Surjective (head L).proj ∧ (head L).ClosedOver ℵ₁ ∧ #Addresses ≤ ℵ₁ ∧
    ∀ {R S : Type} [Preorder R] [Nonempty R] [Preorder S],
      ∀ (σ : Projection R (Board L)) (δ : Projection S R),
        σ.ClosedOver ℵ₁ → δ.QuotientCC ℵ₁ → Exact (compose δ σ) :=
  ⟨inferInstance,Board.size ch inf cap idx sm,(Board.over L).closed cl,Board.knaster ch kn,
    Board.onto L,Board.over L,addresses,fun _ _ o b => exactAfter cl o b⟩
end Singular.Signal
end
