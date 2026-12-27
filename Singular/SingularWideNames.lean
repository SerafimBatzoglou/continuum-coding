import SingularWideActive
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Tickets
open Continuum SmallName Internal Language Value Cardinal Godel
open SingularProduct.Moving (Tag Scale Wiring Columns Stage Book signed select Sep)
open Recipe (decision demand fires activeM activeAt unfoldFires joinEmpty joinOne joinTwo)
variable {κ : Cardinal.{0}} {S : Scale κ} {T : SingularProduct.Moving.Table κ}
    {R : Type} [Preorder R] {w : Wiring κ R (Columns κ)}
    {α : Type} {U B D : Z}

open BoolSet
variable {I J : Type}
abbrev Name (S : Scale κ) (T : SingularProduct.Moving.Table κ)
    {R : Type} [Preorder R] (w : Wiring κ R (Columns κ)) := SmallName κ (Stage S T w)

def translate : Name S T w → Z
  | .node _ _ b x => ZFSet.range fun i => pr (translate (x i)) (condition (b i))

theorem translated (x : Name S T w) : Small κ (translate x) := by
  induction x with
  | node I h b y ih =>
    rw [translate]
    exact smallRange S.infκ _ h fun i => smallPr S.infκ (ih i) (conditionSmall _)

theorem translate_mem (h : #J ≤ κ) (b : J → Stage S T w) (x : J → Name S T w) (s c : Z) :
    pr s c ∈ translate (.node J h b x) ↔
      ∃ j, translate (x j) = s ∧ condition (b j) = c := by
  simp only [translate,ZFSet.mem_range,ZFSet.pair_inj]

def children (g : I → Name S T w) : Name S T w → Prop
  | .node _ _ _ x => ∀ j, ∃ i, g i = x j

theorem descend (a : Name S T w) :
    ∃ I : Type, #I ≤ κ ∧ ∃ g : I → Name S T w, (∀ i, children g (g i)) ∧ ∃ j, g j = a := by
  have inf : ℵ₀ ≤ κ := S.infκ
  induction a with
  | node J h b x ih =>
    choose I sz g sub root eq using ih
    let B := Unit ⊕ (Σ i, I i)
    let f : B → Name S T w := Sum.elim (fun _ => .node J h b x) (fun t => g t.1 t.2)
    have bound : #(Σ i, I i) ≤ κ := by
      rw [mk_sigma]
      exact (sum_le_mk_mul_iSup _).trans
        ((mul_le_mul' h (ciSup_le' sz)).trans_eq (mul_eq_self inf))
    refine ⟨B,?_,f,?_,.inl (),rfl⟩
    · rw [mk_sum,Cardinal.lift_id,Cardinal.lift_id]
      exact (add_le_add (mk_le_aleph0.trans inf) bound).trans_eq (add_eq_self inf)
    · rintro (_|⟨i,k⟩)
      · exact fun j => ⟨.inr ⟨j,root j⟩,eq j⟩
      · change children f (g i k)
        have t := sub i k
        generalize g i k = a at t ⊢
        cases a with
        | node D _ _ _ =>
          intro j
          obtain ⟨l,e⟩ := t j
          exact ⟨.inr ⟨i,l⟩,e⟩

theorem room (g : I → Name S T w) (s : #I ≤ κ) :
    ∃ U : Z, Small κ U ∧ U.IsTransitive ∧ ∀ i, translate (g i) ∈ U := by
  have h := smallRange S.infκ (translate ∘ g) s fun i => translated (g i)
  obtain ⟨U,tr,sz,e⟩ := h
  exact ⟨U,(Height.at_succ S.infκ _).mpr (Height.inside tr (Order.lt_succ_iff.mp sz) _ (fun _ l => l)),tr,
    fun i => tr _ e (ZFSet.mem_range.mpr ⟨i,rfl⟩)⟩

variable [Nonempty (Stage S T w)]
def objects (g : I → Name S T w) := family fun i => (g i).interpretation
def relation (g : I → Name S T w) := family fun i =>
  bSet.pair (name (Stage S T w) (translate (g i))) (g i).interpretation

theorem bagSize (g : I → Name S T w) (s : #I ≤ κ) :
    Packed κ (objects g) ∧ Packed κ (relation g) := by
  have inf : ℵ₀ ≤ κ := S.infκ
  refine ⟨Packed.of_family inf _ s (fun i => subtree inf (g i)),Packed.of_family inf _ s ?_⟩
  intro i
  exact Packed.pair inf (packed inf (translated _)) (subtree inf (g i))

theorem entries (g : I → Name S T w) (i : I) (p : Stage S T w) :
    ((g i).interpretation ∈ᴮ objects g).atCond p ∧
    (bSet.pair (name (Stage S T w) (translate (g i))) (g i).interpretation ∈ᴮ relation g).atCond p :=
  by
    rw [objects,relation,family_mem,family_mem]
    exact ⟨fun q _ => ⟨q,le_rfl,i,eq_refl _ _⟩,fun q _ => ⟨q,le_rfl,i,eq_refl _ _⟩⟩


end Singular.Wide.Tickets
end
