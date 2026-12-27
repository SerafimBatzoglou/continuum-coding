import SingularLiteralThrough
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

variable {s k d x y L : α} {w u : Diagram.O}

variable {m z l t : α} {v : Diagram.O}

open FiniteHeight (Points base)
open FiniteHeight.Tower.Eval (Bits Through)
open Preparation (pathValue)
local notation "Point" => Points 1
variable {B : Bits 1 P} {Z : Obj P} {U V W Y : Point} {b₀ : Bool} {i₀ : Ix K}

theorem fromThrough (z : FiniteHeight.Tower.Eval.Through B p) :
    ∃ w : Candidates K P, CoversLevels w.val p ∧ Consistent B w.val p := by
  obtain ⟨w,e⟩ := giveNodes z
  refine ⟨w,?_,?_⟩
  · intro u q l
    obtain ⟨t,b,v,d⟩ := z.dense u q l
    exact ⟨t,b,v,by rw [e]; exact node_has z d⟩
  intro u v r y q l g h
  rw [e] at g h
  refine ⟨?_,?_,?_⟩
  · apply Value.regular
    intro t m
    obtain ⟨a,b,s,k,d⟩ := g t m
    exact ⟨a,b,Value.down _ k (z.level d)⟩
  · rintro rfl
    obtain ⟨a,b,s,k,d⟩ := g q le_rfl
    obtain ⟨c,i,t,j,f⟩ := h a b
    exact z.unique d f ⟨c,i.trans k,j⟩
  intro lt
  apply Value.regular
  intro t m
  obtain ⟨a,b,s,k,d⟩ := g t m
  obtain ⟨c,i,r',j,f⟩ := h a (b.trans m)
  exact ⟨c,i.trans b,z.coherent lt d f c (i.trans k) j⟩

theorem path_criterion {f : Candidates K P → Value P}
    (h : ∀ w : Candidates K P, ∀ p, (f w).atCond p ↔ CoversLevels w.val p ∧ Consistent B w.val p) :
    (⨆ w, f w) = pathValue B := by
  apply Value.ext
  intro p
  rw [some_at]
  constructor
  · intro i q l
    obtain ⟨t,m,w,a⟩ := i q l
    obtain ⟨u,v⟩ := (h w t).mp a
    exact ⟨t,m,⟨toThrough u v⟩⟩
  intro i q l
  obtain ⟨t,m,⟨b⟩⟩ := i q l
  obtain ⟨w,e⟩ := fromThrough b
  exact ⟨t,m,w,(h w t).mpr e⟩

theorem run_point : Runs (base 1).ord (@rank (base 1)) :=
  ranks (FiniteHeight.Tower.Syntax.first_eq.le.trans enough)

theorem row_levels (cap : Collects ℵ₁ P) (h : LevelsAt g c) :
    (eval g (row m (c 1) (c 1))).atCond p ↔ CoversLevels (g m) p := by
  rw [row,forces_all run_point cap (h 1)]
  unfold CoversLevels
  apply forall_congr'
  intro z
  rw [forces_some run_point (g := add g (ground P (rank z))) (i := some (c 1)) (h 1)]
  simp only [test_eq,truth_link]
  rfl

end Singular.Signal.Literal
end
