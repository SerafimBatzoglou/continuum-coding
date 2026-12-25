module

public import Continuum.CountableForcing

/-! # Producing the groups for a missing tag (ground-model construction) -/

@[expose] public section
namespace Continuum.A
open Cardinal Set Tags Presentation
variable {V I L : Type} [Countable L]

/-- Include each earlier position on each listed vertex. -/
theorem pad (p : A (V × Mu)) (v : L → V) (ν : Mu) (h : ∀ x ∈ p.dom, x.2 < ν) :
    ∃ q ≤ p, (∀ x ∈ q.dom, x.2 < ν) ∧ ∀ l δ, δ < ν → (v l, δ) ∈ q.dom := by
  have small : (Iio ν).Countable := countable_coe_iff.mp (mu_initial ν)
  refine ⟨make _ (p.small.union ((countable_range v).prod small)) p.val,
    make_le subset_union_left (fun _ _ => rfl), ?_, ?_⟩
  · rintro x (hx|hx)
    · exact h x hx
    · exact hx.2
  · exact fun l _ hδ => Or.inr ⟨mem_range_self l, hδ⟩

/-- Select a large family with compatible conditions, a fresh height, and
identical decisions at every corresponding position below that height. -/
theorem uniform_lists (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (big : ℵ₁ < #I)
    (p : I → A (V × Mu)) (v : I → L → V) :
    ∃ (q : I → A (V × Mu)) (t : Set I) (ν : Mu), ℵ₁ < #t ∧
      (∀ i, q i ≤ p i) ∧
      (∀ i ∈ t, ∀ x ∈ (q i).dom, x.2 < ν) ∧
      (∀ i ∈ t, ∀ l δ, δ < ν → (v i l, δ) ∈ (q i).dom) ∧
      (∀ i ∈ t, ∀ k ∈ t, Compatible (q i) (q k)) ∧
      ∀ i ∈ t, ∀ k ∈ t, ∀ l δ, δ < ν → (q i).val (v i l, δ) = (q k).val (v k l, δ) := by
  choose height bound using fun i => (p i).bounded
  choose q le hq filled using fun i => pad (p i) (v i) (height i) (bound i)
  obtain ⟨s, large, good⟩ := knaster ch q big
  obtain ⟨u, sub, sz, same⟩ := Delta.thin aleph0_lt_aleph_one.le s large height
    (le_of_eq (mk_ord_toType _))
  obtain ⟨a, ha⟩ : u.Nonempty := by
    by_contra! h
    simp [h] at sz
  let ν := height a
  let _ := mu_initial ν
  let D := L × {δ : Mu // δ < ν}
  let records (i : I) (x : D) := (q i).val (v i x.1, x.2.val)
  obtain ⟨t, inc, card, eq⟩ := Delta.thin aleph0_lt_aleph_one.le u sz records (mu_functions ch D)
  refine ⟨q, t, ν, card, le, ?_, ?_, ?_, ?_⟩
  · intro i hi x hx
    exact (hq i x hx).trans_eq (same i (inc hi) a ha)
  · intro i hi l δ hδ
    exact filled i l δ (hδ.trans_eq (same a ha i (inc hi)))
  · exact fun i hi k hk => good i (sub (inc hi)) k (sub (inc hk))
  · exact fun i hi k hk l δ hδ => congrFun (eq i hi k hk) (l, ⟨δ, hδ⟩)

/-- Named lists need to be disjoint only on compatible decisions. -/
def DisjointDecisions (p : I → A (V × Mu)) (v : I → L → V) : Prop :=
  ∀ i k, i ≠ k → Compatible (p i) (p k) → ∀ l m, v i l ≠ v k m

/-- Assign arbitrary countably many values at a common fresh coordinate.
Every earlier entry of the corresponding columns agrees. -/
theorem assign {D : Type} [Countable D] (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (big : ℵ₁ < #I)
    (p : I → A (V × Mu)) (v : I → L → V)
    (inj : ∀ i, Function.Injective (v i)) (sep : DisjointDecisions p v)
    (write : D → Mu) :
    ∃ (Y : D ↪ I) (r : A (V × Mu)) (ν : Mu), (∀ a, r ≤ p (Y a)) ∧
      (∀ a l δ, δ ≤ ν → (v (Y a) l,δ) ∈ r.dom) ∧
      (∀ a b l δ, δ < ν → r.val (v (Y a) l,δ) = r.val (v (Y b) l,δ)) ∧
      ∀ a l, r.val (v (Y a) l,ν) = write a := by
  obtain ⟨q, t, ν, card, le, bound, filled, pair, eq⟩ := uniform_lists ch big p v
  obtain ⟨e⟩ : Nonempty (D ↪ t) :=
    (le_def _ _).mp (mk_le_aleph0.trans (aleph0_lt_aleph_one.trans card).le)
  let Y : D ↪ I := e.trans (Function.Embedding.subtype _)
  have mem (a) : Y a ∈ t := (e a).property
  obtain ⟨s, low, dom⟩ := amalgamate (fun a => q (Y a)) fun a b =>
    pair _ (mem a) _ (mem b)
  let f (x : D × L) := (v (Y x.1) x.2, ν)
  have finj : Function.Injective f := by
    rintro ⟨a,l⟩ ⟨b,m⟩ eqf
    have hv : v (Y a) l = v (Y b) m := congrArg Prod.fst eqf
    by_cases he : a = b
    · subst b
      rw [inj _ hv]
    · have co : Compatible (p (Y a)) (p (Y b)) :=
        ⟨s, (low a).trans (le _), (low b).trans (le _)⟩
      exact (sep _ _ (Y.injective.ne he) co _ _ hv).elim
  have new (x) : f x ∉ s.dom := by
    rw [dom]
    intro h
    obtain ⟨a, ha⟩ := mem_iUnion.mp h
    exact (lt_irrefl ν) (bound _ (mem a) _ ha)
  let g := Function.extend f (fun x => write x.1) s.val
  let r := make _ (s.small.union (countable_range f)) g
  have hr : r ≤ s := by
    apply make_le subset_union_left
    intro x hx
    apply Function.extend_apply'
    rintro ⟨a,rfl⟩
    exact new a hx
  have below (a) := hr.trans (low a)
  have seen (a l) : (v (Y a) l,ν) ∈ r.dom := Or.inr ⟨(a,l),rfl⟩
  refine ⟨Y,r,ν,fun a => (below a).trans (le _),?_,?_,?_⟩
  · intro a l δ h
    rcases h.eq_or_lt with rfl|lt
    · exact seen a l
    · exact (below a).1 (filled _ (mem a) l δ lt)
  · intro a b l δ lt
    exact ((below a).2 _ (filled _ (mem a) l δ lt)).trans
      ((eq _ (mem a) _ (mem b) l δ lt).trans ((below b).2 _ (filled _ (mem b) l δ lt)).symm)
  · intro a l
    have hm : r.Matches g := matches_make
    exact (hm _ (seen a l)).symm.trans (finj.extend_apply (fun x => write x.1) s.val (a,l))

/-- For each vertex of Kⱼ, use the image of its copy of ℕ under Y. A single
condition enforces all constraints on the resulting disjoint infinite groups.
The values of the names can vary with the deciding conditions p. -/
theorem groups (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (big : ℵ₁ < #I)
    (p : I → A (V × Mu)) (v : I → L → V)
    (inj : ∀ i, Function.Injective (v i)) (sep : DisjointDecisions p v)
    (j : Mu) (tag : L → Mu) (miss : ∀ l, j ≠ tag l) :
    ∃ (Y : (Slot j × ℕ) ↪ I) (r : A (V × Mu)), (∀ a, r ≤ p (Y a)) ∧
      ∀ z : V → Mu → Mu, r.Matches (Function.uncurry z) →
        ∀ b b₁ b₂, K (rep j) b b₁ b₂ → ∀ n m k l,
          Free (G (tag l)) z (v (Y (b,n)) l) (v (Y (b₁,m)) l) (v (Y (b₂,k)) l) := by
  obtain ⟨Y,r,ν,le,dom,early,fix⟩ := assign ch big p v inj sep
    (fun a : Slot j × ℕ => label j a.1)
  refine ⟨Y,r,le,?_⟩
  intro z hz b b₁ b₂ edge n m k l
  have eq (a d : Slot j × ℕ) (δ) (lt : δ < ν) : z (v (Y a) l) δ = z (v (Y d) l) δ :=
    (hz _ (dom a l δ lt.le)).trans ((early a d l δ lt).trans (hz _ (dom d l δ lt.le)).symm)
  have read (a : Slot j × ℕ) : z (v (Y a) l) ν = label j a.1 :=
    (hz _ (dom a l ν le_rfl)).trans (fix a l)
  exact ⟨ν,fun δ lt => ⟨eq _ _ δ lt,eq _ _ δ lt⟩,
    j,miss l,b,b₁,b₂,read (b,n),read (b₁,m),read (b₂,k),edge⟩

end Continuum.A
