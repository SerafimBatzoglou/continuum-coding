import Continuum.SeparateChoices

/-! # Countably many color cones with compatible array entries and uniform finite supports -/

noncomputable section
namespace Continuum.Preparation.Batch.Arrays
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Prescribe SmallName Test
open BooleanTest.Game (left_at right_at pick_at)
variable {P R V I J X Y : Type} [Preorder P] [Preorder R] {p q : P}
    {ρ : Projection R P} {m : ℕ} {L : LabelsAt P V}

open Exclusion

open Function Sealing
variable {s : I → Set V} {idx : I → Domain} {a : I → P} {root : Set V}

open Iteration.Prescribe.Whole
open Continuum.Preparation.Colors (Slots support finite Trace trace small uniform left_pre right_pre)
variable {S : Type} {y : I → Set S} {o : Set S}

abbrev Extended (S V X Y : Type) := S ⊕ (Sites V X Y ⊕ (Vertices × Mu))
def more (s : Set S) (v : Raw V X Y) (b : (Continuum.A Data)) : Set (Extended S V X Y) :=
  combinedSupport s (combinedSupport (support v) b.dom)

theorem more_small {s : Set S} (h : #s < ℵ₁) (v : Raw V X Y) (b : (Continuum.A Data)) :
    #(more s v b) < ℵ₁ :=
  support_small aleph0_lt_aleph_one.le h (support_small aleph0_lt_aleph_one.le
    ((lt_aleph0_iff_set_finite.mpr (finite v)).trans aleph0_lt_aleph_one)
    (lt_aleph_one_iff.mpr (mk_le_aleph0_iff.mpr b.small.to_subtype)))

@[simp] theorem smaller (s : Set S) (v : Raw V X Y) (b) :
    Sum.inl ⁻¹' more s v b = s := by ext; simp [more,combinedSupport]
@[simp] theorem middle (s : Set S) (v : Raw V X Y) (b) :
    atX ⁻¹' more s v b = support v := by
  change Sum.inl ⁻¹' (Sum.inr ⁻¹' combinedSupport s (combinedSupport (support v) b.dom)) = _
  rw [right_pre,left_pre]
@[simp] theorem last (s : Set S) (v : Raw V X Y) (b) :
    atY ⁻¹' more s v b = b.dom := by
  change Sum.inr ⁻¹' (Sum.inr ⁻¹' combinedSupport s (combinedSupport (support v) b.dom)) = _
  rw [right_pre,right_pre]

theorem choose [Nonempty J] [Countable J] (h : Rich y idx a o p)
    (A : Wide P)
    (cl : NoLists P)
    (sm : ∀ i, #(y i) < ℵ₁) (u : I → Raw V X Y) (b : I → (Continuum.A Data)) :
    ∃ q ≤ p, ∃ g : J → I, Injective (idx ∘ g) ∧ Apart y o g ∧
      (∀ j, (cone (a (g j))).atCond q) ∧ (∃ base, Whole.uniform (u ∘ g) base) ∧
      ∀ i j, Compatible (b (g i)) (b (g j)) := by
  let t i := more (y i) (u i) (b i)
  have z (i) : #(t i) < ℵ₁ := more_small (sm i) _ _
  obtain ⟨w,k,r,sz,e,d⟩ := h.enlarge A
    sm t z Sum.inl (fun _ => (smaller ..).symm)
  have big : Rich t idx a r w := d
  let c := atX ⁻¹' r
  let l := atY ⁻¹' r
  have mid (i) : c ⊆ support (u i) ↔ atX ⁻¹' r ⊆ atX ⁻¹' t i := by
    rw [show atX ⁻¹' t i = support (u i) from middle ..]
  obtain ⟨i,sub⟩ := big.one
  have _ := small ((finite (u i)).subset ((mid i).mpr (preimage_mono sub)))
  have _ : Countable l := mk_le_aleph0_iff.mp
    (lt_aleph_one_iff.mp (right_small (right_small sz)))
  let key i : Trace c × (l → Mu) := (trace c (u i),fun x => (b i).val x.val)
  have size : #(Trace c × (l → Mu)) ≤ width 1 := by
    rw [mk_prod,lift_id,lift_id]
    exact (mul_le_mul' (mk_le_aleph0.trans (infinite 1))
      (small_maps l)).trans_eq (mul_eq_self (infinite 1))
  obtain ⟨v,m,K,f,x,g,ok⟩ := big.chooseKey A key size
  obtain ⟨q,d,j,inj,apart,below⟩ := g.select (J := J) A cl (fun _ => z _)
  let F := f ∘ j
  have sep : Apart t r F := apart
  have same (a b) : key (F a) = key (F b) := (ok _).1.trans (ok _).1.symm
  refine ⟨q,d.trans (m.trans k),F,inj,?_,below,?_,?_⟩
  · rw [e]
    exact sep.map Sum.inl (by intro i; simp [t])
  · apply Preparation.Colors.uniform (r := c)
    · exact ⟨fun i _ => (mid _).mpr (preimage_mono (ok _).2),fun i _ j _ n =>
        sep.map (t := support ∘ u) atX (by intro; simp [t]) i j n⟩
    · exact fun i j => congrArg Prod.fst (same i j)
  · intro i j
    by_cases ne : i = j
    · exact ⟨_,le_rfl,ne ▸ le_rfl⟩
    apply Continuum.A.compatible
    intro a h m
    have hit : a ∈ l :=
      sep.map (t := fun i => (b i).dom) atY (by intro; simp [t]) i j ne ⟨h,m⟩
    exact congrFun (congrArg Prod.snd (same i j)) ⟨a,hit⟩

end Continuum.Preparation.Batch.Arrays
end
