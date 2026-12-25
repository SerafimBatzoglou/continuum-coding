module

public import Continuum.Product
public import Continuum.Tags

/-! # Countable partial functions adding the splitting data -/

@[expose] public section
namespace Continuum
open Cardinal Set

theorem mu_nonempty : Nonempty Mu :=
  mk_ne_zero_iff.mp (by rw [show #Mu = ℵ₁ from mk_ord_toType _]
                        exact (aleph0_pos.trans aleph0_lt_aleph_one).ne')

theorem mu_initial (ν : Mu) : Countable {δ : Mu // δ < ν} := by
  have h := indexOrd_countable ν
  unfold indexOrd at h
  rw [Ordinal.card_typein] at h
  exact mk_le_aleph0_iff.mp h

theorem mu_functions (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (X : Type) [Countable X] :
    #(X → Mu) ≤ ℵ₁ := by
  rw [mk_arrow, lift_id, lift_id, show #Mu = ℵ₁ from mk_ord_toType _]
  refine (power_le_power_left (aleph0_pos.trans aleph0_lt_aleph_one).ne' mk_le_aleph0).trans ?_
  rw [← ch, ← power_mul, mul_eq_self le_rfl]

/-- Default values off the domain are fixed to give the usual partial order. -/
@[ext] structure A (X : Type) where
  dom : Set X
  small : dom.Countable
  val : X → Mu
  off : ∀ x, x ∉ dom → val x = Classical.choice mu_nonempty

namespace A
variable {X I : Type}

def Ext (p q : A X) : Prop := q.dom ⊆ p.dom ∧ ∀ x ∈ q.dom, p.val x = q.val x

instance : PartialOrder (A X) where
  le := Ext
  le_refl _ := ⟨Subset.rfl, fun _ _ => rfl⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1, fun x hx => (h.2 x (k.1 hx)).trans (k.2 x hx)⟩
  le_antisymm p q h k := by
    apply A.ext (Subset.antisymm k.1 h.1)
    funext x
    by_cases hx : x ∈ q.dom
    · exact h.2 x hx
    · exact (p.off x (mt (@k.1 x) hx)).trans (q.off x hx).symm

noncomputable def make (s : Set X) (hs : s.Countable) (g : X → Mu) : A X := by
  classical
  exact ⟨s, hs, fun x => if x ∈ s then g x else Classical.choice mu_nonempty,
    fun _ hx => by simp [hx]⟩

def Matches (p : A X) (g : X → Mu) : Prop := ∀ x ∈ p.dom, g x = p.val x

theorem matches_make {s : Set X} {hs : s.Countable} {g : X → Mu} :
    (make s hs g).Matches g := by
  intro x hx
  change x ∈ s at hx
  simp [make, hx]

theorem Matches.weaken {p q : A X} {g : X → Mu} (h : p.Matches g) (le : p ≤ q) :
    q.Matches g := fun x hx => (h x (le.1 hx)).trans (le.2 x hx)

theorem make_le {s : Set X} {hs : s.Countable} {g : X → Mu} {p : A X}
    (sub : p.dom ⊆ s) (good : p.Matches g) : make s hs g ≤ p :=
  ⟨sub, fun x hx => (matches_make x (sub hx)).symm.trans (good x hx)⟩

theorem agree {p q : A X} (h : Compatible p q) (x : X) (hp : x ∈ p.dom) (hq : x ∈ q.dom) :
    p.val x = q.val x := by
  obtain ⟨_, h, k⟩ := h
  exact (h.2 x hp).symm.trans (k.2 x hq)

theorem compatible {p q : A X} (h : ∀ x ∈ p.dom, x ∈ q.dom → p.val x = q.val x) :
    Compatible p q := by
  classical
  let g (x : X) := if x ∈ p.dom then p.val x else q.val x
  refine ⟨make _ (p.small.union q.small) g, make_le subset_union_left ?_,
    make_le subset_union_right ?_⟩
  · intro x hx
    simp [g, hx]
  · intro x hx
    by_cases hx' : x ∈ p.dom
    · simp [g, hx', h x hx' hx]
    · simp [g, hx']

theorem amalgamate [Countable I] (p : I → A X) (pair : ∀ i j, Compatible (p i) (p j)) :
    ∃ r : A X, (∀ i, r ≤ p i) ∧ r.dom = ⋃ i, (p i).dom := by
  classical
  let g (x : X) := if h : ∃ i, x ∈ (p i).dom then (p h.choose).val x
                   else Classical.choice mu_nonempty
  refine ⟨make _ (countable_iUnion fun i => (p i).small) g, ?_, rfl⟩
  intro i
  apply make_le (subset_iUnion (fun i => (p i).dom) i)
  intro x hx
  have ex : ∃ i, x ∈ (p i).dom := ⟨i, hx⟩
  dsimp [g]
  rw [dite_eq_left ex]
  exact agree (pair _ i) x ex.choose_spec hx

theorem closed (p : ℕ → A X) (dec : Antitone p) : ∃ r, ∀ i, r ≤ p i := by
  obtain ⟨r, h, _⟩ := amalgamate p fun i j =>
    ⟨p (max i j), dec (le_max_left i j), dec (le_max_right i j)⟩
  exact ⟨r, h⟩

theorem knaster (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (p : I → A X) (big : ℵ₁ < #I) :
    ∃ t : Set I, ℵ₁ < #t ∧ ∀ i ∈ t, ∀ k ∈ t, Compatible (p i) (p k) := by
  have small (i : I) : #(p i).dom ≤ ℵ₀ := mk_le_aleph0_iff.mpr (p i).small.to_subtype
  obtain ⟨r, t, sys, large⟩ := Delta.powerset_system le_rfl (by rwa [succ_aleph0])
    (fun i => (p i).dom) (by rwa [succ_aleph0]) small
  rw [succ_aleph0] at large
  have ne : t.Nonempty := by
    by_contra! h
    simp [h] at large
  obtain ⟨i, hi⟩ := ne
  let _ : Countable r := ((p i).small.mono (sys.1 i hi)).to_subtype
  obtain ⟨u, sub, sz, eq⟩ := Delta.thin aleph0_lt_aleph_one.le t large
    (fun i (x : r) => (p i).val x) (mu_functions ch r)
  refine ⟨u, sz, fun i hi k hk => compatible ?_⟩
  intro x hx hy
  by_cases same : i = k
  · rw [same]
  · exact congrFun (eq i hi k hk) ⟨x, sys.2 i (sub hi) k (sub hk) same ⟨hx, hy⟩⟩


/-- Assign values on any countable injected family of unused coordinates. -/
theorem fresh [Countable I] (p : A X) (f : I → X) (inj : Function.Injective f)
    (new : ∀ i, f i ∉ p.dom) (b : I → Mu) :
    ∃ r ≤ p, ∀ g, r.Matches g → ∀ i, g (f i) = b i := by
  let g := Function.extend f b p.val
  refine ⟨make _ (p.small.union (countable_range f)) g, make_le subset_union_left ?_, ?_⟩
  · intro x hx
    apply Function.extend_apply'
    rintro ⟨i, rfl⟩
    exact new i hx
  · intro z hz i
    have hx : f i ∈ p.dom ∪ range f := Or.inr (mem_range_self i)
    exact (hz _ hx).trans ((matches_make (g := g) (hs := p.small.union (countable_range f))
      _ hx).symm.trans (inj.extend_apply b p.val i))

theorem bounded {V : Type} (p : A (V × Mu)) :
    ∃ ν : Mu, ∀ x ∈ p.dom, x.2 < ν := by
  have ncf : ¬ IsCofinal (Prod.snd '' p.dom) := by
    intro h
    have le := (Order.cof_le h).trans <|
      mk_le_aleph0_iff.mpr (p.small.image Prod.snd).to_subtype
    unfold Mu at le
    rw [Ordinal.cof_toType, isRegular_aleph_one.cof_ord] at le
    exact aleph0_lt_aleph_one.not_ge le
  unfold IsCofinal at ncf
  push Not at ncf
  obtain ⟨ν, h⟩ := ncf
  exact ⟨ν, fun x hx => h _ (mem_image_of_mem _ hx)⟩

theorem total (p : A X) (x : X) : ∃ q ≤ p, x ∈ q.dom :=
  ⟨make _ (p.small.insert x) p.val, make_le (subset_insert x _) (fun _ _ => rfl),
    mem_insert _ _⟩

theorem separate {V : Type} (p : A (V × Mu)) {v w : V} (ne : v ≠ w) :
    ∃ r ≤ p, ∀ z : V → Mu → Mu, r.Matches (Function.uncurry z) → z v ≠ z w := by
  obtain ⟨ν, h⟩ := p.bounded
  let f : Bool → V × Mu := fun i => (if i then w else v, ν)
  have inj : Function.Injective f := by
    intro i j
    cases i <;> cases j <;> simp [f, ne, Ne.symm ne]
  let b (i : Bool) := Tags.pair (ν, i.toNat)
  obtain ⟨r, le, fix⟩ := p.fresh f inj (fun i hi => (lt_irrefl ν) (h _ hi)) b
  refine ⟨r, le, ?_⟩
  intro z hz eq
  have one : z v ν = b false := fix _ hz false
  have two : z w ν = b true := fix _ hz true
  have e := Tags.pair.injective (one.symm.trans ((congrFun eq ν).trans two))
  exact Nat.zero_ne_one (congrArg Prod.snd e)

end A
end Continuum
