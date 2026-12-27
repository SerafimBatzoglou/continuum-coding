import SingularLiteralEvents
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

theorem zero {g : α → Obj P} {c : Fin 3 → α} (h : LevelsAt g c) :
    g (c 0) = ground P Ordinal.omega0 := by
  have e : g (c 0) = ground P (FiniteHeight.base 0).ord := h 0
  rw [e,FiniteHeight.base0,ord_aleph0]

theorem one (h : LevelsAt g c) : g (c 1) = ground P (ℵ₁ : Cardinal.{0}).ord := by
  have e : g (c 1) = ground P (FiniteHeight.base 1).ord := h 1
  rw [e,FiniteHeight.Tower.Syntax.first_eq]

theorem addLevels (h : LevelsAt g c) (x : Obj P) : LevelsAt (add g x) (some ∘ c) :=
  fun i => h i

theorem forces_all {e : I → Ordinal.{0}} (r : Runs a e) (cap : Collects ℵ₁ P)
    (h : g i = ground P a) {f : Existential (Option α)} :
    (eval g (.all i f)).atCond p ↔ ∀ u, (eval (add g (ground P (e u))) f).atCond p := by
  rw [r.all cap h,all_at]

theorem forces_some {e : I → Ordinal.{0}} (r : Runs a e) (h : g i = ground P a)
    {f : Existential (Option α)} :
    (eval g (someIn i f)).atCond p ↔ ∀ q ≤ p, ∃ t ≤ q, ∃ u,
      (eval (add g (ground P (e u))) f).atCond t := by
  rw [r.some h,some_at]
  rfl

omit [Nonempty P] in
theorem two_imp (x y z : Value P) :
    (xᶜ ⊔ (yᶜ ⊔ z)).atCond p ↔ ∀ q ≤ p, x.atCond q → y.atCond q → z.atCond q := by
  rw [imp_at]
  exact ⟨fun e q l m => (imp_at ..).mp (e q l m) q le_rfl,
    fun e q l m => (imp_at ..).mpr fun t k => e t (k.trans l) (x.down k m)⟩

omit [Nonempty P] in
theorem four_imp (w x y z b : Value P) :
    (wᶜ ⊔ (xᶜ ⊔ (yᶜ ⊔ (zᶜ ⊔ b)))).atCond p ↔ ∀ q ≤ p, w.atCond q → x.atCond q →
      y.atCond q → z.atCond q → b.atCond q := by
  rw [two_imp]
  exact ⟨fun e q l m n => (two_imp ..).mp (e q l m n) q le_rfl,
    fun e q l m n => (two_imp ..).mpr fun t k => e t (k.trans l) (w.down k m) (x.down k n)⟩

omit [Nonempty P] in
theorem guarded (B : Prop) (x y : Value P) (e : ∀ p, x.atCond p ↔ B) :
    (xᶜ ⊔ y).atCond p ↔ (B → y.atCond p) := by
  rw [imp_at]
  exact ⟨fun z h => z p le_rfl ((e p).mpr h),fun z q l m => y.down l (z ((e q).mp m))⟩

theorem le_test {x y : α} (h : g x = ground P a) (k : g y = ground P b) (p : P) :
    (truth (Language.Matrix.mem y x).neg g).atCond p ↔ a ≤ b := by
  rw [truth,truth,h,k]
  exact ⟨fun z => le_of_not_gt fun l => z p le_rfl (mem_lt l p),
    fun z _ _ t => z.not_gt (lt_of_mem t)⟩

theorem natural_test {x y : α} (h : g x = ground P a) (k : g y = ground P b) (p : P) :
    (truth (Language.Matrix.mem x y) g).atCond p ↔ a < b := by
  rw [truth,h,k]
  exact ⟨lt_of_mem,fun l => mem_lt l p⟩

end Singular.Signal.Literal
end
