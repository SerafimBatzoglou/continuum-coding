import SingularLiteralEventual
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

open FiniteHeight (base)

theorem starts (h : a ≤ K.ord) :
    a = a.card.ord ↔ a < Ordinal.omega0 ∨ (∃ n : ℕ, a = (base n).ord) ∨ a = K.ord := by
  constructor
  · intro m
    rcases h.eq_or_lt with e|e
    · exact .inr (.inr e)
    rcases lt_or_ge a.card ℵ₀ with l|l
    · exact .inl (by rw [← ord_aleph0]; exact lt_ord.mpr l)
    obtain ⟨δ,d⟩ := mem_range_aleph_iff.mpr l
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (aleph_lt_aleph.mp (d.trans_lt (lt_ord.mp e)))
    exact .inr (.inl ⟨n,m.trans (congrArg Cardinal.ord d.symm)⟩)
  rintro (e|⟨n,rfl⟩|rfl)
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp e
    simp
  · rw [card_ord]
  rw [card_ord]

def levels (P : Type) [Preorder P] [Nonempty P] := family (Ladder.lvl P)

theorem level_mem (p : P) :
    (ground P a ∈ᴮ levels P).atCond p ↔ ∃ n : ℕ, a = (base n).ord := by
  rw [levels,family_mem]
  constructor
  · intro e
    obtain ⟨_,_,n,u⟩ := e p le_rfl
    exact ⟨n,point_value u⟩
  rintro ⟨n,rfl⟩ q _
  exact ⟨q,le_rfl,n,eq_refl _ _⟩

theorem eq_test (h : g i = ground P a) (k : g j = ground P b) (p : P) :
    (truth (Language.Matrix.eq i j) g).atCond p ↔ a = b := by
  rw [truth,h,k]
  exact ⟨point_value,fun l => by rw [l]; exact eq_refl _ _⟩

omit [Nonempty P] in
theorem or_test {x y : Value P} {B D : Prop}
    (h : ∀ p, x.atCond p ↔ B) (k : ∀ p, y.atCond p ↔ D) (p : P) :
    (x ⊔ y).atCond p ↔ B ∨ D := by
  constructor
  · intro e
    obtain ⟨q,_,u⟩ := e p le_rfl
    exact u.imp (h q).mp (k q).mp
  intro e q _
  exact ⟨q,le_rfl,e.imp (h q).mpr (k q).mpr⟩

def initialM (o s k d : α) : Mat α :=
  (Language.Matrix.mem d o).or ((Language.Matrix.mem d s).or (Language.Matrix.eq d k))

structure Params (g : α → Obj P) (c : Fin 3 → α) (s k : α) : Prop where
  correct : LevelsAt g c
  table : g s = levels P
  last : g k = ground P K.ord

variable {s k d : α}

theorem Params.up (e : Params g c s k) (u : Obj P) :
    Params (add g u) (some ∘ c) (some s) (some k) :=
  ⟨addLevels e.correct u,e.table,e.last⟩

theorem initial_iff (e : Params g c s k) (l : a ≤ K.ord) (h : g d = ground P a) (p : P) :
    (truth (initialM (c 0) s k d) g).atCond p ↔ a = a.card.ord := by
  have m (p : P) : (truth (Language.Matrix.mem d s) g).atCond p ↔ ∃ n, a = (base n).ord := by
    rw [truth,h,e.table,level_mem]
  rw [initialM,truth_or,truth_or,starts l]
  exact or_test (natural_test h (zero e.correct)) (or_test m (eq_test h e.last)) p

end Singular.Signal.Literal
end
