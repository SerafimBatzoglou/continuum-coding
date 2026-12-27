import SingularAddressExpression
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Address
open Continuum Cardinal Value Set SmallName Internal Language
open FiniteHeight (base Points Context mono)
open FiniteHeight.Tower FiniteHeight.Tower.Syntax FiniteHeight.Values
open Continuum.Index (rank)
local notation "Ix" => Continuum.Index
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {g : α → Obj P}
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def cards (c : Fin 3 → α) : Cards (box α) :=
  fun i h => variableAt (c ⟨i,Nat.lt_succ_of_le h⟩)

def computed (c : Fin 3 → α) (u : Expr α) : Existential α :=
  (FiniteHeight.Tower.Syntax.test le_rfl (cards c) u.pts u.term).formula

def test (c : Fin 3 → α) (u : Expr α) := (computed c u).fromSmall (c 2)

def LevelsAt (g : α → Obj P) (c : Fin 3 → α) :=
  ∀ n : Fin 3, g (c n) = ground P (base n.val).ord

theorem large : base 2 ≤ K :=
  aleph_le_aleph.mpr (Ordinal.natCast_lt_omega0 2).le

theorem raise (cap : Collects ℵ₁ P) (φ : Existential α) (c : α)
    (h : g c = ground P (base 2).ord) :
    cert K g (φ.fromSmall c) = cert (base 2) g φ := by
  have n : Collects (base 2) P := cap.mono Size.aleph12
  have i : ℵ₀ ≤ base 2 := aleph0_le_aleph _
  rw [← cert_eq g (i.trans large) (n.mono large),← cert_eq g i n]
  exact guard_in g φ c h i n _ (fun _ m => top_unique fun q _ => m.in_domain i n large q)

theorem tested (cap : Collects ℵ₁ P) {c : Fin 3 → α} (l : LevelsAt g c)
    {u : Expr α} {x : Points 1} (e : Has g u x) :
    cert K g (test c u) = cert K (Compiled.args P (mu x)) TestFormula.uniform := by
  have k : Levels (cards c) g := fun i h => l ⟨i,Nat.lt_succ_of_le h⟩
  rw [test,raise cap _ _ (l 2),Prescription.atHeight cap large]
  exact test_value (cap.mono Size.aleph12) le_rfl k (j := u.pts) e

end Singular.Signal.Address
end
