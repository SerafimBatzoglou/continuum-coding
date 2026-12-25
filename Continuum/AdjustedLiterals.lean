import Continuum.AdjustedFormula

/-! # Both Boolean literals for the original syntax on the final order -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch.Arrays
open Cardinal Value Language SmallName SmallName.Internal BooleanTest
open Adjusted.Compiled (args body_eq uniform_value)
variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {t : Rows m P}

theorem at_level (s : Basis P m 0) (h : 1 ≤ m) (j : Mu) :
    cert (width (m+1)) (args P j) TestFormula.uniform = test P j :=
  uniform_value j (increasing.monotone (by omega)) (s.collapsed 2 (by omega))
    (s.collect 2 (by omega)) (s.collect _ le_rfl)

theorem in_domain (s : Basis P m 0) (h : 1 ≤ m) (j : Mu)
    (D : Obj P → Value P) (full : ∀ x, Packed (width 2) x → D x = ⊤) :
    existsIn (args P j) TestFormula.uniform D = test P j := by
  have cover := s.collapsed 2 (by omega)
  have cap := s.collect 2 (by omega)
  refine (guard_by (args P j) TestFormula.formula Assembly.Bit.k (κ := height 2) rfl
    (infinite 2) (adjusted_size (infinite 2) (height_le 2) cap cover)
    (packed_cover (infinite 2) (height_le 2) cover) D full).trans ?_
  rw [cert_eq_at _ (infinite 2) cap,Adjusted.Compiled.evaluate cap,body_eq cap,
    Adjusted.Game.game_eq cap]

structure LiteralValues (t : Rows m P) : Prop where
  inner : ∀ j b, cert (width (m+1)) (args P (tag j b)) TestFormula.uniform = lit (t.key j) b
  uniform : ∀ (D : Obj P → Value P), (∀ x, Packed (width 2) x → D x = ⊤) →
    ∀ j b, existsIn (args P (tag j b)) TestFormula.uniform D = lit (t.key j) b

theorem ExactTests.literals (e : ExactTests t) (s : Basis P m 0) (h : 1 ≤ m) :
    LiteralValues t :=
  ⟨fun j b => (at_level s h _).trans (e j b),
    fun D full j b => (in_domain s h _ D full).trans (e j b)⟩

theorem LiteralValues.universe (l : LiteralValues t) (j : Index (height 1)) (b : Bool) :
    existsIn (args P (tag j b)) TestFormula.uniform (fun _ => ⊤) = lit (t.key j) b :=
  l.uniform _ (fun _ _ => rfl) j b

open Iteration.Prescribe (compose)
open Iteration (Plan)
open Iteration.Blocks (Entries)
open FiniteHeight.Values (Jech32 Jech615)

theorem written_literals (m : ℕ) (h : 1 ≤ m) (cb : Jech32) (mc : Jech615) (rule : Fact3Over)
    (club : StationaryName.Jech113aOver) :
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P) (_ : Nonempty (Arrays.Order P Arrays.Data))
      (t : Rows m (Arrays.Order P Arrays.Data))
      (T : Iteration.Trees (FinalBase m (Arrays.codes (Arrays.array P) t)) (Places m))
      (D : Plan T) (_ : Nonempty D.Cond) (Y : Entries D),
      t.Done 0 ∧ Written t D Y ∧ LiteralValues (t.move (priorPlan D)) ∧
      ∃ (A : Type) (_ : Preorder A) (_ : Nonempty A) (π : Projection (Arrays.Order P Arrays.Data) A),
        Iterated (m+2) A ∧ Function.Surjective π.proj ∧
        π.QuotientCC (height (m+2)) ∧ KeepsOver (compose (priorPlan D) π) := by
  obtain ⟨Q,ord,ne,non,r,T,D,e,Y,u,w,tested,rest⟩ := assembled m cb mc rule club
  exact ⟨Q,ord,ne,non,r,T,D,e,Y,u,w,tested.literals w.basis h,rest⟩

end Continuum.Preparation.Batch.Arrays
end
