import SingularLiteralForces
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

def totalM (c : Fin 3 → α) (L x : α) : Existential α :=
  .all (c 1) (someIn (some (c 0))
    (entry (some (some L)) (some (some x)) (some none) none true))

theorem total_iff (cap : Collects ℵ₁ P) (h : LevelsAt g c)
    {L x : α} (z : g x = ground P a) :
    (eval g (totalM c L x)).atCond p ↔ ∀ u : H₁, ∀ q ≤ p, ∃ t ≤ q, ∃ n,
      (listed (g L) a u n).atCond t := by
  rw [totalM,forces_all (ranks enough) cap (one h)]
  apply forall_congr'
  intro u
  erw [forces_some nats (zero (addLevels h _))]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro l
  apply exists_congr
  intro t
  apply and_congr_right
  intro m
  apply exists_congr
  intro n
  rw [entry_at (g := add (add g (ground P (rank u))) (ground P n)) (x := some (some x))
    (y := some none) (z := none) (a := a) (n := n) (u := u) z rfl rfl]
  rfl

def together (c : Fin 3 → α) (L x u v k n : α) :=
  implies (Language.Matrix.mem v u).neg
    ((entry L x u k false).or ((entry L x v n false).or (edgeM c u v k n true)))

theorem together_iff (A : Listed K limit (book ch) P) (h : LevelsAt g c)
    {L x u v k n : α} {U V : H₁} {K' N : ℕ} (z : g x = ground P a)
    (hu : g u = ground P (rank U)) (hv : g v = ground P (rank V))
    (hk : g k = ground P K') (hn : g n = ground P N) :
    (eval g (together c L x u v k n)).atCond p ↔
      (U ≤ V → ∀ q ≤ p, (listed (g L) a U K').atCond q → (listed (g L) a V N).atCond q →
        (edge (Board.names (book ch)) U V K' N).atCond ((see A).proj q)) := by
  have l (r : P) : (truth (Language.Matrix.mem v u).neg g).atCond r ↔ U ≤ V := by
    rw [le_test hu hv,← not_lt,Continuum.Index.rank_lt_rank,not_lt]
  rw [together,imp_eq,imp,guarded _ _ _ l]
  apply imp_congr_right
  intro _
  change (cert K g _).atCond p ↔ _
  rw [cert_or,cert_or]
  change (eval g (entry L x u k false) ⊔ (eval g (entry L x v n false) ⊔
    eval g (edgeM c u v k n true))).atCond p ↔ _
  rw [entry_at z hu hk,entry_at z hv hn,edge_eq A h hu hv hk hn]
  exact two_imp ..

end Singular.Signal.Literal
end
