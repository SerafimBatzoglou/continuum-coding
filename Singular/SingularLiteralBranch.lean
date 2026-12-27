import SingularLiteralEdge
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Literal
open Continuum Cardinal Value Set SmallName Internal Language
open Language.Matrix (add)
open Continuum.Index (rank rank_lt ofOrd rank_ofOrd rank_inj)
open BooleanTest (lit)
local notation "Ix" => Continuum.Index
local notation "H₁" => Continuum.Index ℵ₁
local notation "Mat" => Language.Matrix
variable {P : Type} [Preorder P] [Nonempty P] {α β : Type} {I : Type*} {g : α → Obj P}
    {p q : P} {a b : Ordinal.{0}} {i j : α}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Diagram Stage Address
variable {ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁} {A : Listed K limit (book ch) P}
  {c : Fin 3 → α}

def allPairs (c : Fin 3 → α) (L x : α) : Existential α :=
  (.all (c 1)
    (.all (some (c 1))
    (.all (some (some (c 0)))
    (.all (some (some (some (c 0))))
    (together (some ∘ (some ∘ (some ∘ (some ∘ c)))) (some (some (some (some L)))) (some (some (some (some x))))
      (some (some (some none))) (some (some none)) (some none) none)))))

theorem pairs_iff (A : Listed K limit (book ch) P) (h : LevelsAt g c)
    {L x : α} (z : g x = ground P a) :
    (eval g (allPairs c L x)).atCond p ↔
    ∀ u v : H₁, ∀ k n : ℕ, u ≤ v → ∀ q ≤ p,
      (listed (g L) a u k).atCond q → (listed (g L) a v n).atCond q →
        (edge (Board.names (book ch)) u v k n).atCond ((see A).proj q) := by
  unfold allPairs
  erw [forces_all (ranks enough) A.cap (one h)]
  apply forall_congr'
  intro u
  erw [forces_all (ranks enough) A.cap (one (addLevels h _))]
  apply forall_congr'
  intro v
  erw [forces_all nats A.cap (zero (addLevels (addLevels h _) _))]
  apply forall_congr'
  intro k
  erw [forces_all nats A.cap (zero (addLevels (addLevels (addLevels h _) _) _))]
  apply forall_congr'
  intro n
  exact together_iff A (addLevels (addLevels (addLevels (addLevels h _) _) _) _) (U := u) (V := v)
    (K' := k) (N := n) (a := a) z rfl rfl rfl rfl

def branch (c : Fin 3 → α) (L x : α) := (totalM c L x).and (allPairs c L x)

theorem branch_iff (A : Listed K limit (book ch) P) (h : LevelsAt g c)
    {L x : α} (z : g x = ground P a) :
    (eval g (branch c L x)).atCond p ↔ legal (see A) (listed (g L) a) p := by
  rw [branch,and_eq,inf_at,total_iff A.cap h z,pairs_iff A h z]
  exact ⟨fun e => ⟨e.1,fun u v l q m k n => e.2 u v k n l q m⟩,
    fun e => ⟨e.1,fun u v k n l q m => e.2 u v l q m k n⟩⟩

end Singular.Signal.Literal
end
