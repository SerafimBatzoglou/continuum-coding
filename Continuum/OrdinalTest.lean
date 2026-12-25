module

public import Continuum.Prescribe

/-! # Eliminate the auxiliary presentation from the forced test -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest.Eval
open Cardinal Ordinal Value Set

variable {P : Type} [Preorder P] {p : P} {i : Mu} {t : ℕ → Value P}
abbrev Target (i : Mu) := (ω + indexOrd i).ToType

/-- The full order isomorphism in the definition of Presents. -/
def orderName (i : Mu) (t : ℕ → Value P) (g : ℕ → Target i → Value P) : Value P :=
  (⨅ a, ⨆ z, g a z) ⊓ ((⨅ z, ⨆ a, g a z) ⊓ (injection g ⊓
    ⨅ a, ⨅ b, ⨅ z, ⨅ w,
      (g a z ⊓ g b w)ᶜ ⊔ lit (t (Cantor.pair a b)) (Decidable.decide (z < w))))

theorem along {u : Seq} (e : ℕ ≃ Target i)
    (ok : ∀ a b, u (Cantor.pair a b) = true ↔ e a < e b) (g : ℕ → Target i → Value P) :
    orderName i t g = presentation u t (fun a b => g a (e b)) := by
  have eq (a b) : u (Cantor.pair a b) = Decidable.decide (e a < e b) :=
    Bool.eq_iff_iff.mpr (by rw [ok,decide_eq_true_iff])
  apply Value.ext
  intro p
  simp only [orderName,presentation,inf_at,all_at,injection_at,imp_at,and_imp,eq]
  have total (a : ℕ) : (⨆ z, g a z) = (⨆ b, g a (e b)) := (e.surjective.iSup_comp _).symm
  simp only [total]
  constructor
  · rintro ⟨h,j,m,n⟩
    exact ⟨h,fun z => j (e z),fun a b z w q l x y =>
      (m a b _ _ q l x y).trans e.injective.eq_iff,fun a b z w => n a b (e z) (e w)⟩
  · rintro ⟨h,j,m,n⟩
    refine ⟨h,e.surjective.forall.mpr j,?_,?_⟩
    · intro a b z w
      obtain ⟨z,rfl⟩ := e.surjective z
      obtain ⟨w,rfl⟩ := e.surjective w
      exact fun q l x y => (m a b z w q l x y).trans e.injective.eq_iff.symm
    · intro a b z w
      obtain ⟨z,rfl⟩ := e.surjective z
      obtain ⟨w,rfl⟩ := e.surjective w
      exact n a b z w

def ordinalTest (P : Type) [Preorder P] (i : Mu) : Value P :=
  ⨆ x : Kappa → Real P, ⨆ t, ⨆ g, orderName i t g ⊓
    ⨅ δ, ⨆ c, coloring c ⊓ avoids t (edges x δ) c

theorem remove_rep (P : Type) [Preorder P] (i : Mu) :
    ordinalTest P i = test P i := by
  obtain ⟨e,h⟩ := Tags.represents i
  unfold ordinalTest test witness
  refine iSup_congr fun x => iSup_congr fun t => ?_
  apply le_antisymm
  · apply iSup_le
    intro g
    rw [along e h g]
    exact le_iSup_of_le (fun a b => g a (e b)) le_rfl
  · apply iSup_le
    intro g
    apply le_iSup_of_le (fun a b => g a (e.symm b))
    rw [along e h]
    simp only [e.symm_apply_apply,le_refl]

end Continuum.BooleanTest.Eval
end
