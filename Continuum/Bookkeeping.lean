module

public import Continuum.Addresses
public import Continuum.BranchPreservation
public import Continuum.Size

/-! # Scheduling countable names at later blocks -/

@[expose] public section
namespace Continuum.Bookkeeping
open Cardinal Set Packing

theorem reg : RegularHeight (ℵ_ 3) := by
  rw [← Hereditary.succ_two]
  exact ⟨isRegular_succ bk, regular_kappa.unct.trans_le (Order.le_succ _)⟩

/-- Every block has a distinct successor below Λ. -/
noncomputable def nextBlock : Lambda ↪ Lambda where
  toFun x := Index.ofOrd _ ((isSuccLimit_ord bl).succ_lt (Index.rank_lt x))
  inj' := by
    intro x y e
    apply Index.rank_inj
    apply Order.succ_injective
    simpa only [Index.rank_ofOrd] using congrArg Index.rank e

theorem higher (x : Lambda) : x < nextBlock x := by
  rw [← Index.rank_lt_rank]
  simpa only [nextBlock,Function.Embedding.coeFn_mk,Index.rank_ofOrd] using
    Order.lt_succ (Index.rank x)

noncomputable def pair := (coord bl).pair (coord bl)

theorem pair_lt (x y z w : Lambda) (lt : max x y < max z w) :
    pair.rank (x,y) < pair.rank (z,w) := by
  rw [← Index.rank_lt_rank,Block.rank_eq,Block.rank_eq,Ordinal.typein_lt_typein,
    Block.earlier_iff]
  exact Or.inl lt

/-- The scheduling map is fixed before seeing any names. -/
noncomputable def schedule : Lambda × Lambda ↪ Lambda :=
  (nextBlock.prodMap (Function.Embedding.refl _)).trans pair.rank

theorem later (b ζ : Lambda) : b < schedule (b,ζ) := by
  have mono : StrictMono (fun x => pair.rank (x,x)) := by
    intro x y lt
    exact pair_lt _ _ _ _ (by rwa [max_self,max_self])
  apply lt_of_le_of_lt (mono.id_le b)
  apply pair_lt b b (nextBlock b) ζ
  rw [max_self]
  exact (higher b).trans_le (le_max_left _ _)

variable {X Y : Type}

theorem prod_size (x : #X ≤ ℵ_ 3) (y : #Y ≤ ℵ_ 3) : #(X × Y) ≤ ℵ_ 3 := by
  rw [mk_prod,lift_id,lift_id]
  exact (mul_le_mul' x y).trans_eq (mul_eq_self bl)

/-- Bound the countable subsets by the union of the bounds on proper
initial segments of Λ. Only the initial segments use CH. -/
theorem countable_sets (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (small : #X ≤ ℵ_ 3) : #{s : Set X // s.Countable} ≤ ℵ_ 3 := by
  obtain ⟨e⟩ : Nonempty (X ↪ Lambda) := (le_def _ _).mp (small.trans_eq (mk_ord_toType _).symm)
  let init (i : Lambda) := e ⁻¹' Iio i
  have sz (i) : #(init i) ≤ ℵ_ 2 :=
    (mk_preimage_of_injective e (Iio i) e.injective).trans
      (Order.lt_succ_iff.mp ((Index.small i).trans_eq Hereditary.succ_two.symm))
  let F (i) := range fun s : {s : Set (init i) // s.Countable} =>
    Subtype.val '' s.val
  have cap : #(⋃ i, F i) ≤ ℵ_ 3 :=
    Delta.union_bound bl (mk_ord_toType _).le fun i =>
      mk_range_le.trans ((Size.small_countable_sets ch (sz i)).trans kl_le)
  have sub : {s : Set X | s.Countable} ⊆ ⋃ i, F i := by
    intro s hs
    have small' := (mk_le_aleph0_iff.mpr (countable_coe_iff.mpr hs)).trans_lt reg.unct
    obtain ⟨i,hi⟩ := reg.strict_bound small' (fun x => e x.val)
    have sub' : s ⊆ init i := fun x hx => hi ⟨x,hx⟩
    let t : Set (init i) := Subtype.val ⁻¹' s
    have ct : t.Countable :=
      (show s.Countable from hs).preimage Subtype.val_injective
    refine mem_iUnion.mpr ⟨i,⟨t,ct⟩,Set.ext fun x => ?_⟩
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact hy,fun hx => ⟨⟨x,sub' hx⟩,hx,rfl⟩⟩
  exact (mk_le_mk_of_subset sub).trans cap

/-- Ordinal codes for the block, digit, side and node, respectively. -/
abbrev Entry := Lambda × ℕ × Bool × Mu
abbrev Raw (S : Set Mu) (L : Set (S × Kappa) → RealCode) :=
  (Q L × Cohen (Lambda × ℕ) Bool) × List Entry

theorem cohen_size (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    #(Cohen (Lambda × ℕ) Bool) ≤ ℵ_ 3 := by
  let graph (p : Cohen (Lambda × ℕ) Bool) :
      {s : Set ((Lambda × ℕ) × Option Bool) // s.Countable} :=
    ⟨_,p.fin.countable.image (fun x => (x,p.val x))⟩
  have inj : Function.Injective graph := by
    intro p q eq
    have h (x) (v : Option Bool) :
        (x ∈ p.supp ∧ p.val x = v) ↔ (x ∈ q.supp ∧ q.val x = v) := by
      have he := Set.ext_iff.mp (congrArg Subtype.val eq) (x,v)
      rcases x with ⟨a,b⟩
      simpa [graph,Cohen.supp] using he
    exact le_antisymm (fun x hx => ((h x _).mpr ⟨hx,rfl⟩).2)
      (fun x hx => ((h x _).mp ⟨hx,rfl⟩).2)
  exact (mk_le_of_injective inj).trans (countable_sets ch (prod_size
    (prod_size (mk_ord_toType _).le (mk_le_aleph0.trans bl)) (mk_le_aleph0.trans bl)))

theorem raw_size (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (S : Set Mu)
    (L : Set (S × Kappa) → RealCode) : #(Raw S L) ≤ ℵ_ 3 := by
  refine prod_size (prod_size ((Size.finite_forcing L).trans kl_le) (cohen_size ch))
    ((mk_list_le_max _).trans (max_le bl ?_))
  exact prod_size (mk_ord_toType _).le (prod_size (mk_le_aleph0.trans bl)
    (prod_size (mk_le_aleph0.trans bl) ((mk_ord_toType _).le.trans (Packing.mk_le.trans kl_le))))

variable {P : Type}

/-- The family of entries for a name has size at most countable. -/
theorem names_size (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (small : #P ≤ ℵ_ 3) :
    #{w : Recipe P // w.Countable} ≤ ℵ_ 3 :=
  countable_sets ch (prod_size (mk_le_aleph0.trans bl) small)

def Before (support : P → Set Lambda) (b : Lambda) (w : Recipe P) : Prop :=
  ∀ z ∈ w, ∀ i ∈ support z.2, i < b

theorem bounded (support : P → Set Lambda) (fin : ∀ p, (support p).Finite)
    {w : Recipe P} (hw : w.Countable) : ∃ b, Before support b w := by
  let s := ⋃ z : w, support z.val.2
  let _ := hw.to_subtype
  have cs : s.Countable := countable_iUnion fun z => (fin z.val.2).countable
  obtain ⟨b,hb⟩ := reg.strict_bound
    ((mk_le_aleph0_iff.mpr cs.to_subtype).trans_lt reg.unct) (fun x => x.val)
  exact ⟨b,fun z hz i hi => hb ⟨i,mem_iUnion.mpr ⟨⟨z,hz⟩,hi⟩⟩⟩

theorem bounded_nice [Preorder P] (ccc : CCC P) (support : P → Set Lambda)
    (fin : ∀ p, (support p).Finite) (r : Bits P) (hr : r.Regular) :
    ∃ b w, w.Countable ∧ Before support b w ∧ Recipe.read w = r := by
  obtain ⟨w,hw,e,_⟩ := Bits.nice ccc r hr
  obtain ⟨b,hb⟩ := bounded support fin hw
  exact ⟨b,w,hw,hb,e⟩

/-- An enumeration can be chosen separately at each prefix in the ground
universe. Off the range of the indexing map the empty name is used. -/
theorem enumerate (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (small : #P ≤ ℵ_ 3)
    (available : Set (Recipe P)) (nice : ∀ w ∈ available, w.Countable) :
    ∃ L : Lambda → Recipe P, (∀ w ∈ available, ∃ ζ, L ζ = w) ∧
      ∀ ζ, L ζ ∈ available ∨ L ζ = ∅ := by
  let f : available → {w : Recipe P // w.Countable} := fun w => ⟨_,nice _ w.property⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun z : {w : Recipe P // w.Countable} => z.val) e)
  obtain ⟨e⟩ : Nonempty (available ↪ Lambda) := (le_def _ _).mp
    (((mk_le_of_injective inj).trans (names_size ch small)).trans_eq (mk_ord_toType _).symm)
  let L := Function.extend e Subtype.val (fun _ => (∅ : Recipe P))
  refine ⟨L,fun w hw => ⟨e ⟨w,hw⟩,e.injective.extend_apply _ _ _⟩,?_⟩
  intro ζ
  by_cases ex : ∃ w, e w = ζ
  · obtain ⟨w,rfl⟩ := ex
    left
    unfold L
    rw [e.injective.extend_apply]
    exact w.property
  · exact Or.inr (by simp [L,ex])

def eval (g : Set P) (w : Recipe P) : RealCode := {n | ∃ p ∈ g, (n,p) ∈ w}

/-- Only the schedule and ground lists have to persist. This theorem does
not assume CH in the universe where the names are evaluated. -/
theorem onto (support : P → Set Lambda) (fin : ∀ p, (support p).Finite)
    (ground : Set (Recipe P)) (nice : ∀ w ∈ ground, w.Countable)
    (L : Lambda → Lambda → Recipe P)
    (listed : ∀ b w, w ∈ ground → Before support b w → ∃ ζ, L b ζ = w)
    (g : Set P) (covers : ∀ x : RealCode, ∃ w ∈ ground, eval g w = x)
    (r : Lambda → RealCode) (uses : ∀ b ζ, r (schedule (b,ζ)) = eval g (L b ζ)) :
    Function.Surjective r := by
  intro x
  obtain ⟨w,hw,hx⟩ := covers x
  obtain ⟨b,hb⟩ := bounded support fin (nice w hw)
  obtain ⟨ζ,eq⟩ := listed b w hw hb
  exact ⟨schedule (b,ζ), by rw [uses,eq,hx]⟩

end Continuum.Bookkeeping
