import Continuum.PetalBounds
import Continuum.LocalPositive

/-! # Common prefixes and literal tags for every still available real name -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value Sealing
variable {P R V I J X Y : Type} [Preorder P] [Preorder R]
    {s : I → Set V} {idx : I → Kappa} {a : I → P} {root : Set V} {p : P}

open Function

open Iteration.Prescribe (Raw)
variable {K : Type}

open Iteration.Prescribe SmallName BooleanTest Test
open Iteration.Prescribe.Whole

open FiniteHeight.Tower.Eval
variable {D : Type} {C : Cells 1 P} {π : Projection P ArrayOrder}

structure Prefixes (D : Type) where
  δ : Mu
  tag : D → Mu
  val : D → Iio δ → Mu
  diff : Injective val

theorem Prefixes.size [Countable D] (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    #(Prefixes D) ≤ ℵ₁ := by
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
  refine (sum_le_mk_mul_iSup _).trans ((mul_le_mul' (mk_ord_toType _).le
    (ciSup_le' ?_)).trans_eq (mul_eq_self aleph0_lt_aleph_one.le))
  intro δ
  let _ : Countable (Iio δ) := mu_initial δ
  exact mu_functions ch (D ⊕ (D × Iio δ))

def Prefixes.Fixed (b : Prefixes D) (π : Projection P ArrayOrder)
    (C : Cells 1 P) (e : D ↪ Addresses) (p : P) :=
  (∀ i, (marked C (e i) (b.tag i)).atCond p) ∧
    ∀ z : Addresses → Mu → Mu, (π.proj p).Matches (uncurry z) →
      ∀ i j, z (e i) j.val = b.val i j

theorem Prefixes.Fixed.down {b : Prefixes D} {e : D ↪ Addresses} {q : P}
    (h : b.Fixed π C e p) (k : q ≤ p) : b.Fixed π C e q :=
  ⟨fun i => Value.down _ k (h.1 i),fun z m => h.2 z (m.weaken (π.mono k))⟩

theorem fix_prefixes [Countable D] (cl : ShortClosed ℵ₁ P) (π : Projection P ArrayOrder)
    (C : Cells 1 P) (e : D ↪ Addresses) (p : P) :
    ∃ q ≤ p, ∃ b : Prefixes D, b.Fixed π C e q := by
  obtain ⟨q,l,h⟩ := Batch.together regular_mu cl (mk_le_aleph0.trans_lt aleph0_lt_aleph_one)
    p (fun i a => ∃ b, (lit (keyName C (e i).1) b).atCond a)
    (fun _ a _ => Compiled.lit_cases _ a)
    (fun _ _ _ k h => h.imp fun _ => Value.down _ k)
  choose bits yes using h
  obtain ⟨z,inj,m⟩ := completeRows vertex_size (π.proj q)
  obtain ⟨δ,sep⟩ := Chart.separates e inj
  obtain ⟨a,k,_,same⟩ := fixRows m (countable_range e) δ
  obtain ⟨r,d,w⟩ := π.lift _ _ k
  let u (i : D) (j : Iio δ) := z (e i) j.val
  have mono : Injective u := by
    intro x y eq
    by_contra ne
    obtain ⟨ν,v,g⟩ := sep x y ne
    exact g (congrFun eq ⟨ν,v⟩)
  refine ⟨r,d.trans l,⟨δ,fun i => addressTag (e i).1 (bits i),u,mono⟩,
    fun i => marked_at.mpr ⟨_,rfl,Value.down _ d (yes i)⟩,?_⟩
  exact fun f a i j => (same f (a.weaken w) _ (mem_range_self i) _ j.property.le).symm



theorem Plenty.extend (h : Plenty s idx a root p) (F : I → P → X → Prop)
    (dense : ∀ i q, q ≤ a i → ∃ r ≤ q, ∃ x, F i r x) :
    ∃ (J : Type) (g : J → I) (b : J → P) (x : J → X),
      Plenty (s ∘ g) (idx ∘ g) b root p ∧ ∀ j, b j ≤ a (g j) ∧ F (g j) (b j) (x j) := by
  let U := {w : I × P × X // w.2.1 ≤ a w.1 ∧ F w.1 w.2.1 w.2.2}
  refine ⟨U,fun w => w.val.1,fun w => w.val.2.1,fun w => w.val.2.2,?_,fun w => w.property⟩
  intro q l m B z
  obtain ⟨r,k,i,e,u,v,w⟩ := h q l m B z
  obtain ⟨t,d,x,f⟩ := dense i r e
  exact ⟨t,d.trans k,⟨(i,t,x),d.trans e,f⟩,le_rfl,u,v,w⟩

theorem Plenty.prefixes (h : Plenty s idx a root p) (A : Arithmetic ℵ₁ (ℵ_ 2))
    (f : Factors (ℵ_ 2) P) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (cl : ShortClosed ℵ₁ P)
    (π : Projection P ArrayOrder) (C : Cells 1 P) (c : Layout I Addresses) :
    ∃ q ≤ p, ∃ (J : Type) (g : J → I) (b : J → P) (u : Prefixes c.Single),
      Plenty (s ∘ g) (idx ∘ g) b root q ∧
      ∀ j, b j ≤ a (g j) ∧ u.Fixed π C (c.single (g j)) (b j) := by
  obtain ⟨K,m,b,x,z,k⟩ := h.extend
    (fun i q (u : Prefixes c.Single) => u.Fixed π C (c.single i) q)
    (fun i q _ => fix_prefixes cl π C (c.single i) q)
  obtain ⟨q,l,J,e,u,h',v⟩ := z.chooseKey A f x (Prefixes.size ch)
  refine ⟨q,l,J,m ∘ e,b ∘ e,u,h',fun j => ⟨(k _).1,?_⟩⟩
  rw [← (v j).1]
  exact (k _).2

end Continuum.Preparation
end
