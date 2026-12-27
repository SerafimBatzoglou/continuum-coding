import SingularLiteralOnLevel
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

def allNodes (c : Fin 3 → α) (L u : α) (t : Fin 4 → α) (k : ℕ) (j : Bool) : Existential α :=
  (.all (c 0)
    (.all (some (c 0))
    (.all (some (some (c 0)))
    (.all (some (some (some (c 0))))
    (onLevel (some ∘ (some ∘ (some ∘ (some ∘ c)))) (some (some (some (some L)))) (some (some (some (some u))))
      (some ∘ (some ∘ (some ∘ (some ∘ t)))) ![(some (some (some none))),(some (some none)),(some none),none] k j)))))

theorem allNodes_iff (A : Listed K limit (book ch) P) (h : LevelsAt g c)
    {L u : α} {l : H₁} {t : Fin 4 → α} {b : Fin 4 → Diagram.O}
    (hu : g u = ground P (rank l)) (ht : ∀ i, g (t i) = ground P (b i)) (k : ℕ) (j : Bool) :
    (eval g (allNodes c L u t k j)).atCond p ↔
      ∀ n : Fin 4 → ℕ, ∀ q ≤ p, (∀ i, (listed (g L) (b i) l (n i)).atCond q) →
        (lit (Board.mark (book ch) l n k) j).atCond ((see A).proj q) := by
  let H (n : Fin 4 → ℕ) := ∀ q ≤ p, (∀ i, (listed (g L) (b i) l (n i)).atCond q) →
    (lit (Board.mark (book ch) l n k) j).atCond ((see A).proj q)
  have all : (∀ n, H n) ↔ ∀ i j k n, H ![i,j,k,n] := by
    refine ⟨fun e _ _ _ _ => e _,fun e n => ?_⟩
    have l : ![n 0,n 1,n 2,n 3] = n := by funext i; fin_cases i <;> rfl
    exact l ▸ e (n 0) (n 1) (n 2) (n 3)
  refine Iff.trans ?_ all.symm
  unfold allNodes
  erw [forces_all nats A.cap (zero h)]
  apply forall_congr'
  intro n₀
  erw [forces_all nats A.cap (zero (addLevels h _))]
  apply forall_congr'
  intro n₁
  erw [forces_all nats A.cap (zero (addLevels (addLevels h _) _))]
  apply forall_congr'
  intro n₂
  erw [forces_all nats A.cap (zero (addLevels (addLevels (addLevels h _) _) _))]
  apply forall_congr'
  intro n₃
  refine onLevel_iff (u := some (some (some (some u)))) (L := some (some (some (some L))))
    (t := some ∘ (some ∘ (some ∘ (some ∘ t))))
    (v := ![some (some (some none)),some (some none),some none,none]) A (addLevels (addLevels (addLevels (addLevels h (ground P n₀)) (ground P n₁)) (ground P n₂)) (ground P n₃)) (l := l)
    (b := b) (n := ![n₀,n₁,n₂,n₃]) hu ht ?_ k j
  intro i
  fin_cases i <;> rfl

end Singular.Signal.Literal
end
