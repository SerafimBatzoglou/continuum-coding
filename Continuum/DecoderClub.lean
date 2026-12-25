import Continuum.GroundColumns
import Continuum.ClubValues

/-! # Club witnesses in the table decoder, evaluated on all ordinal slots -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
open Tower Tower.Syntax Iteration.Final BooleanTest
variable {i n : ℕ} {ρ : Cardinal.{0}}

open Set StationaryName
variable {I : Type}

omit [Nonempty P] in
theorem guard_sup (s : Set I) (g : I → Value P) :
    (⨆ i, Value.const P (i ∈ s) ⊓ g i) = ⨆ i : s, g i.val := by
  apply Value.ext
  intro p
  rw [some_at,some_at]
  constructor
  · intro a q l
    obtain ⟨r,d,i,h,u⟩ := a q l
    exact ⟨r,d,⟨i,h⟩,u⟩
  · intro a q l
    obtain ⟨r,d,i,u⟩ := a q l
    exact ⟨r,d,i.val,i.property,u⟩

omit [Nonempty P] in
theorem step_sup (x y : Points i) (g : Points i → Value P) :
    (⨆ k, Value.const P (x < k) ⊓ (Value.const P (k < y) ⊓ g k)) =
      ⨆ k : Ioo x y, g k.val := by
  simp only [← inf_assoc,Compiled.const_and]
  exact guard_sup (Ioo x y) g

omit [Nonempty P] in
theorem guard_inf (s : Set I) (g : I → Value P) :
    (⨅ i, (Value.const P (i ∈ s))ᶜ ⊔ g i) = ⨅ i, ⨅ _ : i ∈ s, g i := by
  apply Value.ext
  intro p
  simp only [all_at,imp_at]
  exact ⟨fun h i a => h i p le_rfl a,fun h i q d a => Value.down _ d (h i a)⟩

theorem at_all (o : Ordinal.{0}) (v : α → Obj P) (a : α)
    (f : Language.Matrix (Option α)) (e : v a = ground P o) :
    truth (.all a f) v = ⨅ i : o.ToType, truth f (add v (below P o i)) :=
  truth_all_family _ _ _ _ (e.trans (ground_eq ..))

theorem at_ex (o : Ordinal.{0}) (v : α → Obj P) (a : α)
    (f : Language.Matrix (Option α)) (e : v a = ground P o) :
    truth (Language.Matrix.ex a f) v = ⨆ i : o.ToType, truth f (add v (below P o i)) :=
  truth_ex _ _ _ _ (e.trans (ground_eq ..))

theorem club_eval (h : base i ≤ base m) (D : C.Domain (Codec.ordinal h).val) (S : C.Ref a)
    (e : v D.ref.slot = ground P (base i).ord) :
    truth (Codec.club h D S).formula v = Tower.Full.club ((Tower.Full.points P i).trace (v S.slot)) := by
  let g := (Tower.Full.points P i).trace (v S.slot)
  have pos (x : Points i) : (⨆ j, Value.const P (j < x) ⊓ g j) =
      ⨆ j : Iio x, g j.val := guard_sup (Iio x) g
  have step (x : Points i) :
      (⨅ j, Value.const P (¬ j < x) ⊔ ⨆ k : Ioo j x, g k.val) =
        ⨅ j, ⨅ _ : j < x, ⨆ k : Ioo j x, g k.val := by
    simp only [← Compiled.const_neg]
    exact guard_inf (Iio x) _
  simp (disch := simp only [Language.Matrix.add_some,e]) only [Codec.club,
    Context.Bounded.congr,Context.Bounded.and,Context.Bounded.imp,Context.Bounded.neg,
    Context.Domain.all,Context.Domain.ex,Context.Domain.up,Context.last,Context.Ref.up,
    Context.Ref.inside,at_all (base i).ord,at_ex (base i).ord,t_and,t_neg,truth_imp,t_mem,
    Compiled.slot_mem,Compiled.const_neg,Language.Matrix.add_some,Language.Matrix.add_none]
  change ((⨅ x, ⨆ j, Value.const P (¬ j < x) ⊓ g j) ⊓
    ⨅ x, ((⨆ j, Value.const P (j < x) ⊓ g j) ⊓
      ⨅ j, Value.const P (¬ j < x) ⊔
        ⨆ k, Value.const P (j < k) ⊓ (Value.const P (k < x) ⊓ g k))ᶜ ⊔ g x) =
      Tower.Full.club g
  simp only [Template.Boolean.unbounded,pos,step_sup,step,Tower.Full.club]

end Continuum.FiniteHeight.Values
end
