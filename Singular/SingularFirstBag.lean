import SingularFirstMatrix
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.First
open Continuum Language Cardinal Godel
open Language.Matrix (add add_none add_some)
open Param (Slots Test key ask give phi)
variable {κ : Cardinal.{0}} {α : Type}

open SmallName Internal Value
open FiniteHeight.Template.Boolean (inj inj_subst inj_witness lists list_truth)
open SingularProduct.Moving (Relative)
open SingularProduct.Moving.Bound (onto)
variable {P Q : Type} [Preorder P] [Preorder Q] {μ : Cardinal.{0}}
    {p : P} {β γ : Ordinal.{0}}

theorem groundCeiling (inf : ℵ₀ ≤ μ) (lt : μ.ord < β)
    (h : ∀ γ < β, γ.card ≤ μ) (p : P) : Ceiling β μ p := by
  refine ⟨inf,lt,fun γ l => ?_⟩
  by_cases e : γ = 0
  · exact Or.inl e
  right
  have n : Nonempty γ.ToType := ⟨Ordinal.ToType.mk ⟨0,pos_of_ne_zero e⟩⟩
  obtain ⟨f⟩ : Nonempty (γ.ToType ↪ μ.ord.ToType) :=
    (Cardinal.le_def _ _).mp ((mk_toType γ).le.trans ((h γ l).trans_eq (mk_ord_toType μ).symm))
  exact SingularProduct.Moving.Bound.old (Function.invFun f)
    (fun j => ⟨f j,(Function.leftInverse_invFun f.injective j).symm⟩) p

variable [Nonempty P]
theorem bag (inf : ℵ₀ ≤ κ) (sm : β.card ≤ κ) (h : Ceiling β μ p) :
    ∃ w : Candidates κ P, (lists (ground P β) (ground P μ.ord) w.val).atCond p := by
  have bound : μ ≤ κ := (card_ord _).symm.le.trans
    ((Ordinal.card_le_card h.2.1.le).trans sm)
  have localW (i : β.ToType) :
      ∃ f : Candidates κ P, (inj (below P β i) (ground P μ.ord) f.val).atCond p := by
    rcases h.2.2 _ i.toOrd.property with e|a
    · have size : i.toOrd.val.card ≤ μ := by rw [e,Ordinal.card_zero]; exact zero_le
      obtain ⟨f,m,d⟩ := inj_witness h.1 size p
      obtain ⟨I,k,g⟩ := m
      exact ⟨⟨f,I,k.trans bound,g⟩,d⟩
    exact injectName inf bound ((Ordinal.card_le_card i.toOrd.property.le).trans sm) a
  choose g hg using localW
  let y := family (Subtype.val ∘ g)
  have a : Packed κ y :=
    Packed.of_family inf _ ((mk_toType β).le.trans sm) (fun i => (g i).property)
  refine ⟨⟨y,a⟩,?_⟩
  change (lists (ground P β) (ground P μ.ord) y).atCond p
  rw [lists,all_at]
  intro x
  apply (imp_at ..).mpr
  intro q d m
  apply (some_at ..).mpr
  intro t k
  rw [ground_eq] at m
  obtain ⟨u,j,i,e⟩ := (family_mem ..).mp m t k
  exact ⟨u,j,(g i).val,family_entry (Subtype.val ∘ g) i u,
    inj_subst (eq_flip e) (eq_refl _ _) (Value.down _ (j.trans (k.trans d)) (hg i))⟩

theorem escape (inf : ℵ₀ ≤ κ) (sm : β.card ≤ κ) (h : Ceiling β μ p) :
    ∃ w : Candidates κ P, ∀ α : Type, ∀ k b : α, ∀ v : α → Obj P,
      (v k =ᴮ ground P β).atCond p → v b = w.val → (truth (bounded k b) v).atCond p := by
  obtain ⟨w,a⟩ := bag inf sm h
  refine ⟨w,fun α k b v eq wb => ?_⟩
  have m := mem_subst (eq_refl _ _) (eq_flip eq) (mem_lt h.2.1 p)
  have q : (truth (Language.Matrix.listOf Slot.k Slot.b Slot.w)
      (slots (v k) (ground P μ.ord) (v k) (v b))).atCond p := by
    rw [wb]
    apply truth_subst _ (v := slots (ground P β) (ground P μ.ord) (ground P β) w.val)
    · rw [list_truth]
      exact a
    intro i
    cases i <;> first | exact eq_flip eq | exact eq_refl _ _
  rw [list_truth] at q
  unfold bounded
  apply BoolSet.witnessAt _ _ _ _ m
  rw [show Language.Matrix.all (some k)
    (Language.Matrix.ex (some (some b)) (Language.Matrix.inj (some none) (some (some none)) none))
    = Language.Matrix.listOf (some k) none (some b) from rfl,list_truth]
  exact q

end Singular.Wide.First
end
