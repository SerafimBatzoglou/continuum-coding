module

public import Continuum.Exclusion

/-! # Deciding antichains and countable names for the level product -/

@[expose] public section
namespace Continuum
open Cardinal Set
variable {P : Type} [Preorder P]

def Incompatible (p q : P) := ¬ Compatible p q

def CCC (P : Type) [Preorder P] : Prop :=
  ∀ t : Set P, t.Pairwise Incompatible → t.Countable

theorem Thins.ccc (h : Thins ℵ₀ P) : CCC P := by
  intro t ht
  rw [← countable_coe_iff, ← mk_le_aleph0_iff]
  by_contra! big
  obtain ⟨u,b,sz,below,freq⟩ := h (fun i : t => i.val) big
  have inf : u.Infinite := fun fin => (lt_aleph0_iff_set_finite.mpr fin).not_ge sz.le
  obtain ⟨i,hi⟩ := inf.nonempty
  obtain ⟨k,hk,both⟩ := freq _ sdiff_subset (inf.sdiff (finite_singleton i)) _ (below i hi)
  exact ht i.property k.property (fun eq => hk.2 (Subtype.ext eq.symm)) both

theorem Level.ccc {V X Y : Type} {L : Set V → RealCode} : CCC (Level L X Y) :=
  Thins.ccc (level_product isRegular_aleph0 (fun _ => Delta.finite_roots))

theorem antichain (s : Set P) :
    ∃ t ⊆ s, t.Pairwise Incompatible ∧ ∀ p ∈ s, ∃ q ∈ t, Compatible p q := by
  let D : Set (Set P) := {t | t ⊆ s ∧ t.Pairwise Incompatible}
  have upper (c : Set (Set P)) (hc : c ⊆ D) (chain : IsChain (· ⊆ ·) c) :
      ∃ t ∈ D, ∀ x ∈ c, x ⊆ t := by
    refine ⟨⋃₀ c, ⟨sUnion_subset fun _ hx => (hc hx).1, ?_⟩, fun _ hx => subset_sUnion_of_mem hx⟩
    intro p hp q hq ne
    obtain ⟨x,hx,px⟩ := mem_sUnion.mp hp
    obtain ⟨y,hy,qy⟩ := mem_sUnion.mp hq
    obtain ⟨z,hz,xz,yz⟩ := chain.directedOn _ hx _ hy
    exact (hc hz).2 (xz px) (yz qy) ne
  obtain ⟨t, ht, max⟩ := zorn_subset D upper
  refine ⟨t, ht.1, ht.2, ?_⟩
  intro p hp
  by_contra! bad
  have ins : insert p t ∈ D := by
    refine ⟨insert_subset_iff.mpr ⟨hp, ht.1⟩, pairwise_insert.mpr ⟨ht.2, ?_⟩⟩
    intro q hq _
    refine ⟨bad _ hq, ?_⟩
    rintro ⟨r, rq, rp⟩
    exact bad _ hq ⟨r,rp,rq⟩
  have mem : p ∈ t := max ins (subset_insert _ _) (mem_insert _ _)
  exact bad _ mem ⟨p,le_rfl,le_rfl⟩

namespace Bits

@[ext] theorem ext {x y : Bits P} (h : x.bit = y.bit) : x = y := by
  cases x
  cases y
  congr

def Regular (r : Bits P) : Prop :=
  ∀ n p, (∀ q ≤ p, ∃ u ≤ q, r.bit n u) → r.bit n p

theorem nice (ccc : CCC P) (r : Bits P) (reg : r.Regular) :
    ∃ u : Recipe P, u.Countable ∧ Recipe.read u = r ∧
      ∀ n, {p | (n,p) ∈ u}.Pairwise Incompatible := by
  choose t sub anti pred using fun n => antichain {p | r.bit n p}
  let u : Recipe P := {x | x.2 ∈ t x.1}
  refine ⟨u, ?_, ?_, anti⟩
  · have sc : (⋃ n, Prod.mk n '' t n).Countable :=
      countable_iUnion fun n => (ccc _ (anti n)).image _
    apply sc.mono
    intro x hx
    apply mem_iUnion.mpr
    exact ⟨x.1,x.2,hx,rfl⟩
  · have eq : (Recipe.read u).bit = r.bit := by
      funext n p
      apply propext
      constructor
      · intro h
        apply reg
        intro q le
        obtain ⟨v,hv,a,ha,va⟩ := h q le
        exact ⟨v,hv,r.stable _ _ _ va (sub _ ha)⟩
      · intro h q le
        obtain ⟨a, ha, v, hv, va⟩ := pred n q (r.stable _ _ _ le h)
        exact ⟨v,hv,a,ha,va⟩
    exact ext eq

end Bits

theorem Recipe.regular (u : Recipe P) : (Recipe.read u).Regular := by
  intro n p dense q le
  obtain ⟨v, hv, bit⟩ := dense _ le
  obtain ⟨w, hw, h⟩ := bit v le_rfl
  exact ⟨w, hw.trans hv, h⟩

/-- A partially decided value has at most countably many possibilities. -/
theorem CCC.countable_decisions {X : Type} (ccc : CCC P) (D : X → P → Prop)
    (unique : ∀ x y p q, D x p → D y q → Compatible p q → x = y) :
    {x | ∃ p, D x p}.Countable := by
  let t := {x | ∃ p, D x p}
  choose f hf using fun x : t => x.property
  have inc : (range f).Pairwise Incompatible := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ ne co
    exact ne (congrArg f (Subtype.ext (unique _ _ _ _ (hf x) (hf y) co)))
  have inj : Function.Injective f := by
    intro x y eq
    exact Subtype.ext (unique _ _ _ _ (hf x) (hf y) ⟨_, le_rfl, eq.le⟩)
  let _ := (ccc _ inc).to_subtype
  exact countable_coe_iff.mp (Equiv.ofInjective f inj).injective.countable


/-- Move the individual bounds chosen in a ccc extension back to one
ground height on a large subfamily. A decision relation need not be total
for this bound. -/
theorem CCC.common_height {I : Type} (ccc : CCC P) (big : ℵ₁ < #I)
    (D : I → Mu → P → Prop)
    (unique : ∀ i x y p q, D i x p → D i y q → Compatible p q → x = y) :
    ∃ (t : Set I) (γ : Mu), ℵ₁ < #t ∧ ∀ i ∈ t, ∀ x p, D i x p → x < γ := by
  choose bound high using fun i => bound_mu (ccc.countable_decisions (D i) (unique i))
  obtain ⟨t,_,sz,same⟩ := Delta.thin aleph0_lt_aleph_one.le univ (by rwa [mk_univ])
    bound (le_of_eq (mk_ord_toType _))
  obtain ⟨i, hi⟩ : t.Nonempty := by
    by_contra! h
    simp [h] at sz
  exact ⟨t,bound i,sz,fun k hk x p h => (high k _ ⟨p,h⟩).trans_eq (same k hk i hi)⟩

namespace Exclusion
open Function

def LowAt {I : Type} (n : I → Bits P) (β : Mu) : Triples I :=
  fun x y w => ∀ (p : P) (ν : Mu),
    Bits.Enumeration (Bits.common (n x) (n y) (n w)) (Projection.id _) p ν → ν < β

/-- Remove the countable-presentation hypothesis on names by using the
chain condition in the full product. -/
theorem after_regular {I V X Y : Type} {tag : V → Mu} {z : V → Mu → Mu} {j : Mu}
    (groups : Supplies j tag z) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (big : ℵ₁ < #I) (inj : Injective z)
    (n : I → Bits (Level (Labels.label tag z) X Y)) (reg : ∀ i, (n i).Regular) :
    ∃ β : Mu, Labels.zero < β ∧ ∀ (d : I → Mu × Mu)
      (q : I → Level (Labels.label tag z) X Y), Nonempty (Schedule j (LowAt n β) d q) := by
  choose u small read _ using fun i => (n i).nice Level.ccc (reg i)
  obtain ⟨β, pos, sched⟩ := after_bound groups ch big inj u small
  have eq : Below u β = LowAt n β := by
    unfold Below LowAt
    simp only [read]
  rw [eq] at sched
  exact ⟨β,pos,sched⟩

end Exclusion
end Continuum
