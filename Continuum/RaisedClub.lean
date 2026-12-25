import Continuum.RaisedColumns
import Continuum.DecoderClub

/-! # The original club formula on arbitrary ordinal domains -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)
open Preparation
open Preparation.Batch (width infinite height_le)
open Values (pointAt at_rank Reads reads_lex)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
open Tower Tower.Syntax Iteration.Final BooleanTest
variable {i n : ℕ} {ρ : Cardinal.{0}}


open Set StationaryName
open Values (at_all at_ex guard_sup guard_inf)
variable {κ μ : Cardinal.{0}}

def club (c : Continuum.Index κ → Value P) :=
  (⨅ u, ⨆ v : Ici u, c v.val) ⊓
    ⨅ u, ((⨆ v : Iio u, c v.val) ⊓
      ⨅ v, ⨅ _ : v < u, ⨆ w : Ioo v u, c w.val)ᶜ ⊔ c u

omit [Nonempty P] in
theorem club_iff (c : Continuum.Index κ → Value P) : (club c).atCond p ↔ ClubAt c p := by
  simp only [club,inf_at,all_at,imp_at,and_imp,ClubAt]
  exact and_congr_right fun _ => ⟨fun h q l u => h u q l,fun h u q l => h q l u⟩

omit [Nonempty P] in
theorem unbounded (c : Continuum.Index κ → Value P) (i : Continuum.Index κ) :
    (⨆ j : Continuum.Index κ, Value.const P (¬ j < i) ⊓ c j) = ⨆ j : Ici i, c j.val := by
  apply Value.ext
  intro p
  rw [some_at,some_at]
  constructor
  · intro h q d
    obtain ⟨r,k,j,b,u⟩ := h q d
    exact ⟨r,k,⟨j,le_of_not_gt b⟩,u⟩
  · intro h q d
    obtain ⟨r,k,j,u⟩ := h q d
    exact ⟨r,k,j.val,not_lt_of_ge j.property,u⟩

omit [Nonempty P] in
theorem step_sup (x y : Continuum.Index κ) (g : Continuum.Index κ → Value P) :
    (⨆ k, Value.const P (x < k) ⊓ (Value.const P (k < y) ⊓ g k)) =
      ⨆ k : Ioo x y, g k.val := by
  simp only [← inf_assoc,Compiled.const_and]
  exact guard_sup (Ioo x y) g

theorem club_eval (h : base i ≤ base m) (D : C.Domain (Codec.ordinal h).val) (S : C.Ref a)
    (e : v D.ref.slot = ground P κ.ord) :
    truth (Codec.club h D S).formula v = club ((Coordinates.ord P κ.ord).trace (v S.slot)) := by
  let g := (Coordinates.ord P κ.ord).trace (v S.slot)
  have pos (x : Continuum.Index κ) : (⨆ j, Value.const P (j < x) ⊓ g j) =
      ⨆ j : Iio x, g j.val := guard_sup (Iio x) g
  have step (x : Continuum.Index κ) :
      (⨅ j, Value.const P (¬ j < x) ⊔ ⨆ k : Ioo j x, g k.val) =
        ⨅ j, ⨅ _ : j < x, ⨆ k : Ioo j x, g k.val := by
    simp only [← Compiled.const_neg]
    exact guard_inf (Iio x) _
  simp (disch := simp only [Language.Matrix.add_some,e]) only [Codec.club,
    Context.Bounded.congr,Context.Bounded.and,Context.Bounded.imp,Context.Bounded.neg,
    Context.Domain.all,Context.Domain.ex,Context.Domain.up,Context.last,Context.Ref.up,
    Context.Ref.inside,at_all κ.ord,at_ex κ.ord,t_and,t_neg,truth_imp,t_mem,
    Compiled.slot_mem,Compiled.const_neg,Language.Matrix.add_some,Language.Matrix.add_none]
  change ((⨅ x, ⨆ j, Value.const P (¬ j < x) ⊓ g j) ⊓
    ⨅ x, ((⨆ j, Value.const P (j < x) ⊓ g j) ⊓
      ⨅ j, Value.const P (¬ j < x) ⊔
        ⨆ k, Value.const P (j < k) ⊓ (Value.const P (k < x) ⊓ g k))ᶜ ⊔ g x) =
      club g
  simp only [unbounded,pos,step_sup,step,club]

end Continuum.FiniteHeight.Raised
end
