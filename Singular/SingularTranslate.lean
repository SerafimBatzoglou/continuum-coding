import SingularEvalSyntax
import SingularJoint
noncomputable section
open scoped Flypitch bSet
namespace Singular.Recipe
open Continuum SmallName Internal Language Value Cardinal Godel SingularProduct BoolSet
variable {T : Trees} {I J : Type}

abbrev Name (T : Trees) := SmallName K (Visible T)

def translate : Name T → Z
  | .node _ _ b x => ZFSet.range fun i => pr (translate (x i)) (condition (b i))

theorem translated (x : Name T) : Inside (translate x) := by
  induction x with
  | node I h b y ih =>
    rw [translate]
    exact smallRange _ h fun i => smallPr (ih i) (conditionSmall _)

theorem translate_mem (h : #J ≤ K) (b : J → Visible T) (x : J → Name T) (s c : Z) :
    pr s c ∈ translate (.node J h b x) ↔
      ∃ j, translate (x j) = s ∧ condition (b j) = c := by
  simp only [translate,ZFSet.mem_range,ZFSet.pair_inj]

def children (g : I → Name T) : Name T → Prop
  | .node _ _ _ x => ∀ j, ∃ i, g i = x j

theorem descend (a : Name T) :
    ∃ I : Type, #I ≤ K ∧ ∃ g : I → Name T, (∀ i, children g (g i)) ∧ ∃ j, g j = a := by
  have inf : ℵ₀ ≤ K := aleph0_le_aleph _
  induction a with
  | node J h b x ih =>
    choose I sz g sub root eq using ih
    let B := Unit ⊕ (Σ i, I i)
    let f : B → Name T := Sum.elim (fun _ => .node J h b x) (fun t => g t.1 t.2)
    have bound : #(Σ i, I i) ≤ K := by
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

theorem room (g : I → Name T) (s : #I ≤ K) :
    ∃ U : Z, Inside U ∧ U.IsTransitive ∧ ∀ i, translate (g i) ∈ U := by
  have h := smallRange (translate ∘ g) s fun i => translated (g i)
  rw [height] at h
  obtain ⟨U,tr,sz,e⟩ := h
  exact ⟨U,Height.inside tr (Order.lt_succ_iff.mp sz) _ (fun _ l => l),tr,
    fun i => tr _ e (ZFSet.mem_range.mpr ⟨i,rfl⟩)⟩

variable [Nonempty (Visible T)]
def objects (g : I → Name T) := family fun i => (g i).interpretation
def relation (g : I → Name T) := family fun i =>
  bSet.pair (name (Visible T) (translate (g i))) (g i).interpretation

theorem bagSize (g : I → Name T) (s : #I ≤ K) :
    Packed K (objects g) ∧ Packed K (relation g) := by
  have inf : ℵ₀ ≤ K := aleph0_le_aleph _
  refine ⟨Packed.of_family inf _ s (fun i => subtree inf (g i)),Packed.of_family inf _ s ?_⟩
  intro i
  exact Packed.pair inf (packed inf (by rw [← height]; exact translated _)) (subtree inf (g i))

theorem entries (g : I → Name T) (i : I) (p : Visible T) :
    ((g i).interpretation ∈ᴮ objects g).atCond p ∧
    (bSet.pair (name (Visible T) (translate (g i))) (g i).interpretation ∈ᴮ relation g).atCond p :=
  by
    rw [objects,relation,family_mem,family_mem]
    exact ⟨fun q _ => ⟨q,le_rfl,i,eq_refl _ _⟩,fun q _ => ⟨q,le_rfl,i,eq_refl _ _⟩⟩

end Singular.Recipe
end
