import SingularLiteralBranch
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

def onLevel (c : Fin 3 → α) (L u : α) (t v : Fin 4 → α) (k : ℕ) (j : Bool) :=
  let f (i : Fin 4) := entry L (t i) u (v i) false
  (f 0).or ((f 1).or ((f 2).or ((f 3).or (fixed c u k v j))))

theorem or_eq (f h : Existential α) : eval g (f.or h) = eval g f ⊔ eval g h :=
  cert_or _ _ _

theorem onLevel_iff (A : Listed K limit (book ch) P) (h : LevelsAt g c)
    {L u : α} {l : H₁} {t v : Fin 4 → α} {b : Fin 4 → Diagram.O} {n : Fin 4 → ℕ}
    (hu : g u = ground P (rank l)) (ht : ∀ i, g (t i) = ground P (b i))
    (hv : ∀ i, g (v i) = ground P (n i)) (k : ℕ) (j : Bool) :
    (eval g (onLevel c L u t v k j)).atCond p ↔
      ∀ q ≤ p, (∀ i, (listed (g L) (b i) l (n i)).atCond q) →
        (lit (Board.mark (book ch) l n k) j).atCond ((see A).proj q) := by
  simp only [onLevel,or_eq,entry_at (ht _) hu (hv _),fixed_value A h hu k hv j,← Table.pull_lit]
  let r i := listed (g L) (b i) l (n i)
  let w := BooleanTest.pull (see A) (lit (Board.mark (book ch) l n k) j)
  refine (four_imp (r 0) (r 1) (r 2) (r 3) w).trans ?_
  constructor
  · exact fun e q m f => e q m (f 0) (f 1) (f 2) (f 3)
  intro e q m f₀ f₁ f₂ f₃
  apply e q m
  intro i
  fin_cases i
  · exact f₀
  · exact f₁
  · exact f₂
  exact f₃

end Singular.Signal.Literal
end
