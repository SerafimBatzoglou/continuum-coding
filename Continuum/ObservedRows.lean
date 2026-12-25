import Continuum.SplitCompletions

/-! # The first-stage names for split labels and prefix colors -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName Limits
open BooleanTest.Game (pick_at left_at right_at)

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

open BooleanTest Test
variable {B : Set Mu} {z w : V → Mu → Mu}

variable {a : A (V × Mu)} {δ : Mu}

def observe (F : (V → Mu → Mu) → Prop) : Value (A (V × Mu)) :=
  Value.close fun a => ∀ z, Function.Injective z → a.Matches (Function.uncurry z) → F z

theorem seen {F : (V → Mu → Mu) → Prop}
    (h : ∀ z, Function.Injective z → a.Matches (Function.uncurry z) → F z) :
    (observe F).atCond a := fun b l => ⟨b,le_rfl,fun z i m => h z i (m.weaken l)⟩

theorem evaluate {F : (V → Mu → Mu) → Prop} (v : (observe F).atCond a)
    (size : #V ≤ ℵ_ 2) (m : a.Matches (Function.uncurry z))
    {D : Set V} (sm : D.Countable) (ν : Mu)
    (h : ∀ w, Function.Injective w → Agrees D ν z w → F w → F z) : F z := by
  obtain ⟨b,l,_,eq⟩ := fixRows m sm ν
  obtain ⟨c,k,s⟩ := v b l
  obtain ⟨w,i,u⟩ := completeRows size c
  exact h w i (eq _ (u.weaken k)) (s w i u)

def splitLabels (t : V → Mu) : LabelsAt (A (V × Mu)) V :=
  fun s m => observe fun z => m ∈ Labels.label t z s

theorem split_value (t : V → Mu) {x y u : V} (d : Distinct x y u) (size : #V ≤ ℵ_ 2)
    (m : a.Matches (Function.uncurry z)) (inj : Function.Injective z) :
    ∃ b ≤ a, ∀ c ≤ b, ∀ n,
      (splitLabels t {x,y,u} n).atCond c ↔ n ∈ Labels.label t z {x,y,u} := by
  obtain ⟨ν,h⟩ := label_local t inj d
  obtain ⟨b,l,_,same⟩ := fixRows m (show ({x,y,u} : Set V).Countable by simp) ν
  refine ⟨b,l,fun c k n => ⟨?_,?_⟩⟩
  · intro v
    obtain ⟨e,f,g⟩ := v c le_rfl
    obtain ⟨w,i,r⟩ := completeRows size e
    rw [← h w i (same _ (r.weaken (f.trans k)))]
    exact g w i r
  · intro hn
    apply seen
    intro w i r
    rw [h w i (same _ (r.weaken k))]
    exact hn

abbrev Palette (δ : Mu) := (Iio δ → Mu) ↪ Mu

theorem palette (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (δ : Mu) : Nonempty (Palette δ) := by
  let _ := mu_initial δ
  exact (le_def _ _).mp ((mu_functions ch {i : Mu // i < δ}).trans_eq (mk_ord_toType ℵ₁).symm)

def painted (e : Palette δ) (v : V) (i : Mu) :=
  observe fun z => e (fun j => z v j.val) = i

theorem paint_read {e : Palette δ} {v : V} {i : Mu} (size : #V ≤ ℵ_ 2)
    (m : a.Matches (Function.uncurry z))
    (force : (painted e v i).atCond a) : e (fun j => z v j.val) = i := by
  apply evaluate force size m (countable_singleton v) δ
  intro w _ h eq
  exact (congrArg e (funext (fun j : Iio δ => h _ (mem_singleton v) _ (le_of_lt j.property)))).trans eq


theorem paint_colors (size : #V ≤ ℵ_ 2) (π : Projection P (A (V × Mu)))
    (e : Palette δ) (g : Kappa → V) (p : P) :
    Colors (fun i j => pull π (painted e (g i) j)) p := by
  constructor
  · intro i
    apply (some_at ..).mpr
    intro q _
    let z := Function.curry (π.proj q).val
    have m : (π.proj q).Matches (Function.uncurry z) := fun _ _ => rfl
    obtain ⟨a,l,_,h⟩ := fixRows m (countable_singleton (g i)) δ
    obtain ⟨r,k,u⟩ := π.lift q a l
    refine ⟨r,k,e (fun j => z (g i) j.val),seen ?_⟩
    intro w _ fit
    exact congrArg e (funext (fun j : Iio δ =>
      (h w (fit.weaken u) _ (mem_singleton _) _ (le_of_lt j.property)).symm))
  · intro x i j q _ v w
    let z := Function.curry (π.proj q).val
    have m : (π.proj q).Matches (Function.uncurry z) := fun _ _ => rfl
    exact (paint_read size m v).symm.trans (paint_read size m w)


end Continuum.Iteration.Prescribe
end
