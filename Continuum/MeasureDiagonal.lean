import Continuum.MeasureFilter

/-! # Diagonal unions of arbitrary Boolean families on the old support -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Large
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q : P} {δ ζ : Cardinal.{0}}
  {x y A B : Obj P}

variable (U : NormalFine δ ζ (Value P))
variable (large : ℵ₀ < δ)

namespace NormalFine
section
omit [Nonempty P]

theorem choose_total (i₀ : Index ζ) (a : Index ζ → Value P) :
    ∃ f : Index ζ → Value P, (⨆ i, f i) = ⊤ ∧ (∀ i j, i ≠ j → f i ⊓ f j = ⊥) ∧
      ∀ i, f i ⊓ (⨆ j, a j) ≤ a i := by
  let b i := a i ⊔ (Value.const P (i = i₀) ⊓ (⨆ j, a j)ᶜ)
  let f i := b i ⊓ ⨅ j : Set.Iio i, (b j.val)ᶜ
  have dis (i j : Index ζ) (l : i < j) (q : P) (x : (f i).atCond q) (y : (f j).atCond q) :
      False := (all_at ..).mp y.2 ⟨i,l⟩ q le_rfl x.1
  refine ⟨f,top_unique ?_,?_,?_⟩
  · intro p _
    apply (some_at ..).mpr
    intro q _
    let S := {i | ∃ r ≤ q, (b i).atCond r}
    have ne : S.Nonempty := by
      by_cases w : ∃ i, ∃ r ≤ q, (a i).atCond r
      · obtain ⟨i,r,l,v⟩ := w
        exact ⟨i,r,l,left_at v⟩
      refine ⟨i₀,q,le_rfl,right_at ⟨rfl,?_⟩⟩
      intro r l t
      obtain ⟨s,k,i,v⟩ := (some_at ..).mp t r le_rfl
      exact w ⟨i,s,k.trans l,v⟩
    obtain ⟨i,⟨r,l,h⟩,least⟩ := wellFounded_lt.has_min S ne
    exact ⟨r,l,i,h,(all_at ..).mpr fun j s d u => least _ ⟨s,d.trans l,u⟩ j.property⟩
  · intro i j e
    apply bot_unique
    intro q h
    rcases lt_or_gt_of_ne e with l|l
    · exact dis i j l q h.1 h.2
    · exact dis j i l q h.2 h.1
  · intro i p h
    apply Value.regular
    intro q l
    obtain ⟨r,k,w|w⟩ := h.1.1 q l
    · exact ⟨r,k,w⟩
    · exact (w.2 r le_rfl (Value.down _ (k.trans l) h.2)).elim

include large in
theorem diagonal (k : δ ≤ ζ) (a : Domain δ ζ → Index ζ → Value P) :
    U.U (fun d => ⨆ i : d.val, a d i.val) ≤ ⨆ i, U.U fun d => a d i := by
  obtain ⟨i₀⟩ := Index.nonempty (large.le.trans k)
  let b (d : Domain δ ζ) (i : Index ζ) := Value.const P (i ∈ d.val) ⊓ a d i
  choose f t e v using fun d => choose_total i₀ (b d)
  let D := fun d : Domain δ ζ => ⨆ i : d.val, a d i.val
  have cover (d : Domain δ ζ) : D d ≤ ⨆ i, b d i := by
    refine iSup_le fun i => le_iSup_of_le i.val ?_
    exact fun _ h => ⟨i.property,h⟩
  have h : U.U D ≤ ⨆ i, U.U fun d => f d i := by
    refine (U.mono large ?_).trans (U.normal f t e)
    intro d p m
    apply (some_at ..).mpr
    intro q l
    have tt : (⨆ i, f d i).atCond q := by rw [t]; trivial
    obtain ⟨r,k,i,h⟩ := (some_at ..).mp tt q le_rfl
    have u := v d i r ⟨h,cover d r (Value.down _ (k.trans l) m)⟩
    exact ⟨r,k,⟨i,u.1⟩,h⟩
  intro p m
  apply (some_at ..).mpr
  intro q l
  obtain ⟨r,o,i,g⟩ := (some_at ..).mp (h p m) q l
  refine ⟨r,o,i,?_⟩
  have h' : (U.U (fun d => f d i ⊓ D d)).atCond r := by
    rw [U.meet large (fun d => f d i) D]
    exact ⟨g,Value.down _ (o.trans l) m⟩
  exact U.mono large (a := fun d => f d i ⊓ D d) (b := fun d => a d i)
    (fun d s w => (v d i s ⟨w.1,cover d s w.2⟩).2) r h'
end
end NormalFine

end Continuum.Large
end
