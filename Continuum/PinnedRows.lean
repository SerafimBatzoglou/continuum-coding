import Continuum.RichFamilies

/-! # Fixing countably many tag values and separating row prefixes -/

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

variable {D : Type} {C : Rows m P} {π : Projection P (Continuum.A Data)}

theorem small_maps (X : Type) [Countable X] : #(X → Mu) ≤ width 1 := by
  rw [mk_arrow,lift_id,lift_id]
  exact (power_le_power_right mu_le).trans
    ((power_le_power_left (aleph0_pos.trans_le (infinite 1)).ne' mk_le_aleph0).trans_eq
      (power_width (Nat.lt_succ_self 0)))

theorem prefix_size [Countable D] :
    #(Prefixes D) ≤ width 1 := by
  let T (δ : Mu) := D ⊕ (D × Iio δ)
  let E (b : Prefixes D) : Σ δ, T δ → Mu :=
    ⟨b.δ,Sum.elim b.tag (fun x => b.val x.1 x.2)⟩
  have inj : Injective E := by
    rintro ⟨δ,t,x,d⟩ ⟨η,u,y,e⟩ h
    obtain ⟨rfl,h⟩ := Sigma.mk.inj h
    have k := eq_of_heq h
    have m : t = u := funext fun i => congrFun k (Sum.inl i)
    have n : x = y := funext fun i => funext fun j => congrFun k (Sum.inr (i,j))
    subst u y
    rfl
  refine (mk_le_of_injective inj).trans ?_
  rw [mk_sigma]
  refine (sum_le_mk_mul_iSup _).trans ((mul_le_mul' mu_le
    (ciSup_le' ?_)).trans_eq (mul_eq_self (infinite 1)))
  intro δ
  let _ : Countable (Iio δ) := mu_initial δ
  exact small_maps (D ⊕ (D × Iio δ))

def Pinned (b : Prefixes D) (π : Projection P (Continuum.A Data))
    (C : Rows m P) (e : D ↪ Vertices) (p : P) :=
  (∀ i, (marked C (e i) (b.tag i)).atCond p) ∧
    ∀ z : Vertices → Mu → Mu, (π.proj p).Matches (uncurry z) →
      ∀ i j, z (e i) j.val = b.val i j

theorem Pinned.down {b : Prefixes D} {e : D ↪ Vertices} {q : P}
    (h : Pinned b π C e p) (k : q ≤ p) : Pinned b π C e q :=
  ⟨fun i => Value.down _ k (h.1 i),fun z m => h.2 z (m.weaken (π.mono k))⟩

theorem fix_prefixes [Countable D] (cl : NoLists P) (π : Projection P (Continuum.A Data))
    (C : Rows m P) (e : D ↪ Vertices) (p : P) :
    ∃ q ≤ p, ∃ b : Prefixes D, Pinned b π C e q := by
  obtain ⟨q,l,h⟩ := cl (mk_le_aleph0.trans_lt (height_reg 0).unct)
    (fun i => lit (C.key (e i).1)) p (fun i =>
      (some_at ..).mpr (fun q _ => Compiled.lit_cases _ q))
  choose bits yes using h
  obtain ⟨z,inj,m⟩ := complete (π.proj q) (countable_range e)
  have iz : Injective (z ∘ e) := fun x y h => e.injective
    (inj (mem_range_self x) (mem_range_self y) h)
  obtain ⟨δ,sep⟩ := Chart.separates (Embedding.refl D) iz
  obtain ⟨a,k,_,same⟩ := fixRows m (countable_range e) δ
  obtain ⟨r,d,w⟩ := π.lift _ _ k
  let u (i : D) (j : Iio δ) := z (e i) j.val
  have mono : Injective u := by
    intro x y eq
    by_contra ne
    obtain ⟨ν,v,g⟩ := sep x y ne
    exact g (congrFun eq ⟨ν,v⟩)
  refine ⟨r,d.trans l,⟨δ,fun i => tag (e i).1 (bits i),u,mono⟩,
    fun i => marked_at.mpr ⟨_,rfl,Value.down _ d (yes i)⟩,?_⟩
  exact fun f a i j => (same f (a.weaken w) _ (mem_range_self i) _ j.property.le).symm

theorem Rich.prefixes (h : Rich s idx a root p) (A : Wide P)
     (cl : NoLists P)
    (π : Projection P (Continuum.A Data)) (C : Rows m P) (c : Layout I Vertices) :
    ∃ q ≤ p, ∃ (J : Type) (g : J → I) (b : J → P) (u : Prefixes c.Single),
      Rich (s ∘ g) (idx ∘ g) b root q ∧
      ∀ j, b j ≤ a (g j) ∧ Pinned u π C (c.single (g j)) (b j) := by
  obtain ⟨K,m,b,x,z,k⟩ := h.extend
    (fun i q (u : Prefixes c.Single) => Pinned u π C (c.single i) q)
    (fun i q _ => fix_prefixes cl π C (c.single i) q)
  obtain ⟨q,l,J,e,u,h',v⟩ := z.chooseKey A x prefix_size
  refine ⟨q,l,J,m ∘ e,b ∘ e,u,h',fun j => ⟨(k _).1,?_⟩⟩
  rw [← (v j).1]
  exact (k _).2

end Continuum.Preparation.Batch.Arrays
end
