import SingularLink
import Continuum.BooleanProjections
/-! Concrete forcing for the intermediate model. It keeps the old
    conditions and orders them by implication on the generated algebra. -/
namespace SingularProduct
open Continuum Set Cardinal
variable {T : Trees}

structure Visible (T : Trees) where
  out : All T

instance : Preorder (Visible T) where
  le p q := ∀ x, Generated T x → x.atCond q.out → x.atCond p.out
  le_refl _ _ _ t := t
  le_trans _ _ _ a b x h t := a x h (b x h t)

noncomputable def cut (q : Visible T) : Value (All T) :=
  sInf {x | Generated T x ∧ x.atCond q.out}

theorem cutAt (q : Visible T) (p : All T) : (cut q).atCond p ↔ (⟨p⟩ : Visible T) ≤ q :=
  ⟨fun h x g t => h x ⟨g,t⟩,fun h x m => h x m.1 m.2⟩

theorem cutGen (q : Visible T) : Generated T (cut q) := by
  let S := {x : Value (All T) | Generated T x ∧ x.atCond q.out}
  have gen : Generated T (sSup ((fun v : Value (All T) => vᶜ) '' S)) := by
    apply Generated.join
    rintro _ ⟨x,⟨g,_⟩,rfl⟩
    exact .neg g
  have e : (sSup ((fun v : Value (All T) => vᶜ) '' S))ᶜ = sInf S := by
    apply le_antisymm
    · apply le_sInf
      intro y hy
      have h : yᶜ ≤ sSup ((fun v : Value (All T) => vᶜ) '' S) :=
        le_sSup (mem_image_of_mem _ hy)
      simpa using compl_le_compl h
    · apply le_compl_comm.mpr
      apply sSup_le
      rintro _ ⟨x,hx,rfl⟩
      exact compl_le_compl (sInf_le hx)
  rw [cut,← e]
  exact .neg gen

def showPart (T : Trees) : Projection (All T) (Visible T) where
  proj := Visible.mk
  mono := fun _ _ l x _ t => x.down l t
  lift p q l := by
    by_contra! h
    have d : (cut q)ᶜ.atCond p := by
      intro r k a
      exact h r k ((cutAt q _).mp a)
    have no := l _ (.neg (cutGen q)) d
    exact no q.out le_rfl ((cutAt q _).mpr le_rfl)

theorem ontoPart (T : Trees) : Function.Surjective (showPart T).proj :=
  fun p => ⟨p.out,rfl⟩

theorem visibleValues (x : Value (All T)) :
    Generated T x ↔ ∃ y : Value (Visible T), BooleanTest.pull (showPart T) y = x := by
  constructor
  · intro g
    refine ⟨⟨fun q => x.atCond q.out,fun l t => l x g t,?_⟩,Value.ext fun _ => Iff.rfl⟩
    intro p h
    apply x.regular
    intro q l
    obtain ⟨s,k,t⟩ := h _ ((showPart T).mono l)
    obtain ⟨r,u,d⟩ := (showPart T).lift _ s k
    exact ⟨r,u,d x g t⟩
  · rintro ⟨y,rfl⟩
    let S := cut '' {p | y.atCond p}
    have eq : BooleanTest.pull (showPart T) y = sSup S := by
      apply le_antisymm
      · intro p h
        exact le_sSup (s := S) (mem_image_of_mem cut h) p ((cutAt _ _).mpr le_rfl)
      · apply sSup_le
        rintro _ ⟨q,hq,rfl⟩ p hp
        exact y.down ((cutAt q p).mp hp) hq
    rw [eq]
    apply Generated.join
    rintro _ ⟨q,_,rfl⟩
    exact cutGen q
end SingularProduct
