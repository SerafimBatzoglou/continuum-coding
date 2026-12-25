import Continuum.AddressValues
import Continuum.ExactFormula

/-! # Bounded inputs and two-sided tests in the decoder -/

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

def Levels (c : Cards C) (v : C.Slot → Obj P) :=
  ∀ i (h : i ≤ m), v (c i h).slot = ground P (base i).ord

theorem Levels.up {c : Cards C} (s : Levels c v) {X : Type} (e : X → V m) (x : Obj P) :
    Levels (Cards.up c e) (add v x) := fun i h => s i h

theorem Levels.extend {c : Cards C} (s : Levels c v) {X : Type}
    (R : V m → V m → X → Prop) (x y : Obj P) :
    Levels (Cards.extend c R) (add (add v x) y) := fun i h => s i h

theorem packed_point (h : ρ ≤ base m) (i : Continuum.Index ρ) :
    Packed (base m) (pointAt P i) :=
  Packed.ground_packed (aleph0_le_aleph _) _
    ((Ordinal.card_le_card i.toOrd.property.le).trans ((card_ord _).le.trans h))

theorem at_point (h : i ≤ m) (x : Γ → Points i) (X : C.Ref (fun γ => coord h (x γ)))
    {j : Points i} (e : v X.slot = pointAt P j) (p : P) :
    Computes X.term v (pointAt P j) p := by
  rw [← e]
  exact ref_value _ (e.symm ▸ packed_point (mono h) j) _

variable {X : Type} {e : X → V m}

theorem each (cap : Collects (base m) P) (D : C.Domain e) {g : Γ × X → Prop}
    (f : (C.bind e).Code g) (h : ρ ≤ base m)
    (u : v D.ref.slot = ground P ρ.ord) :
    cert (base m) v (D.each f).formula =
      ⨅ j : Continuum.Index ρ, cert (base m) (add v (pointAt P j)) f.formula := by
  have sz : Packed (base m) (v D.ref.slot) := by
    rw [u]
    exact Packed.ground_packed (aleph0_le_aleph _) _ ((card_ord _).le.trans h)
  exact cert_all_family _ (aleph0_le_aleph _) cap _ _ _ (u.trans (ground_eq ..)) sz

theorem twice (cap : Collects (base m) P) (D : C.Domain e) {g : Γ → X → X → Prop}
    (f : ((C.bind e).bind e).Code (fun z => g z.1.1 z.1.2 z.2)) (h : ρ ≤ base m)
    (u : v D.ref.slot = ground P ρ.ord) :
    cert (base m) v (each₂ D f).formula =
      ⨅ j : Continuum.Index ρ, ⨅ k : Continuum.Index ρ,
        cert (base m) (add (add v (pointAt P j)) (pointAt P k)) f.formula := by
  rw [each₂,each cap _ _ h u]
  exact iInf_congr fun _ => each cap _ _ h u

theorem by_bit {b : Γ → Bool} {g : Γ → Bool → Prop}
    (test : C.Bounded (fun γ => b γ = true)) (f : ∀ i, C.Code (fun γ => g γ i)) :
    cert (base m) v (Context.byBit (v := b) (p := g) test f).formula =
      reads (truth test.formula v) fun i => cert (base m) v (f i).formula := by
  simp only [Context.byBit,Context.Code.congr,Context.Code.or,Context.Code.and,
    Context.Bounded.code,Context.Bounded.neg,cert_or,cert_and _ (aleph0_le_aleph _),
    cert_fromBounded _ (aleph0_le_aleph _),Compiled.t_neg,reads]
  rw [iSup_bool_eq]
  rfl

theorem bool_all {g : Γ → Bool → Prop} (f : ∀ i, C.Code (fun γ => g γ i)) :
    cert (base m) v (Context.boolAll (p := g) f).formula =
      ⨅ i, cert (base m) v (f i).formula := by
  simp only [Context.boolAll,Context.Code.congr,Context.Code.and,
    cert_and _ (aleph0_le_aleph _),iInf_bool_eq,inf_comm]

theorem three_all {g : Γ → Fin 3 → Prop} (f : ∀ i, C.Code (fun γ => g γ i)) :
    cert (base m) v (Context.threeAll (p := g) f).formula =
      ⨅ i, cert (base m) v (f i).formula := by
  simp only [Context.threeAll,Context.Code.congr,Context.Code.and,cert_and _ (aleph0_le_aleph _)]
  apply Value.ext
  intro p
  rw [inf_at,inf_at,all_at]
  constructor
  · rintro ⟨h,k,l⟩ i
    fin_cases i <;> assumption
  · exact fun h => ⟨h _,h _,h _⟩

end Continuum.FiniteHeight.Values
end
