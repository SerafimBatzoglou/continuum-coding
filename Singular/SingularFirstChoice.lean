import SingularFirstClosed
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

theorem extendOnto (lt : 0 < γ) (h : β.card ≤ μ)
    (a : onto β γ p) : onto μ.ord γ p := by
  obtain ⟨e⟩ : Nonempty (β.ToType ↪ μ.ord.ToType) :=
    (Cardinal.le_def _ _).mp ((mk_toType β).le.trans (h.trans_eq (mk_ord_toType μ).symm))
  obtain ⟨f,fn,hit⟩ := a
  let F (j : μ.ord.ToType) (y : γ.ToType) := ⨆ i : {i // e i = j}, f i.val y
  apply totalize lt F
  · intro q l i x y a b
    obtain ⟨r,d,⟨j,rfl⟩,v⟩ := (some_at ..).mp a q le_rfl
    obtain ⟨t,m,⟨k,g⟩,z⟩ := (some_at ..).mp b r d
    obtain rfl := e.injective g
    exact fn.single t (m.trans (d.trans l)) _ _ _ (Value.down _ m v) z
  intro y
  apply (some_at ..).mpr
  intro q k
  obtain ⟨r,l,i,j,u,rfl⟩ := hit y q k
  exact ⟨r,l,e i,(le_iSup (fun t : {v // e v = e i} => f t.val y) ⟨i,rfl⟩) r u⟩

variable [Nonempty P]
theorem listChoice {x w : Obj P} (h : (lists (ground P β) x w).atCond p)
    (m : γ < β) : ∃ f, (inj (ground P γ) x f).atCond p := by
  have a := (imp_at ..).mp ((all_at ..).mp h (ground P γ)) p le_rfl (mem_lt m p)
  obtain ⟨f,b⟩ := bSet.maximum_principle
    (fun z : Obj P => z ∈ᴮ w ⊓ inj (ground P γ) x z) (by
      intro u v q t
      refine ⟨mem_subst t.1 (eq_refl _ _) t.2.1,?_⟩
      let r (z : Obj P) : Option (Option Unit) → Obj P :=
        add (add (fun _ => z) x) (ground P γ)
      have ev (z : Obj P) : truth (Language.Matrix.inj none (some none) (some (some ())))
          (r z) = inj (ground P γ) x z := truth_inj ..
      rw [← ev]
      apply truth_subst _ (v := r u)
      · rw [ev]
        exact t.2.2
      rintro (_|(_|_))
      · exact eq_refl _ _
      · exact eq_refl _ _
      · exact t.1)
  rw [b] at a
  exact ⟨f,a.2⟩


end Singular.Wide.First
end
