module

public import Continuum.Hereditary

/-! # Equivalence of the outer sentence with the typed enumeration clauses -/

@[expose] public section
namespace Continuum.Hereditary
open Cardinal Ordinal Language

def decode (x : RealInH) : RealCode := {n | mem (nat n) x.val}

theorem decode_inj : Function.Injective decode := by
  intro x y eq
  apply Subtype.ext
  apply ext
  intro u
  by_cases h : mem u O
  · obtain ⟨n,rfl⟩ := mem_O h
    exact Set.ext_iff.mp eq n
  · exact iff_of_false (fun a => h (x.property _ a)) (fun a => h (y.property _ a))

noncomputable def reals : RealCode ≃ RealInH := (Equiv.ofBijective decode
  ⟨decode_inj, fun x => by
    obtain ⟨y,hy⟩ := real_exists x
    exact ⟨y,Set.ext hy⟩⟩).symm

theorem reals_mem (x : RealCode) (n : ℕ) :
    mem (nat n) (reals x).val ↔ n ∈ x :=
  Set.ext_iff.mp (reals.symm_apply_apply x) n

theorem index_lt (b : Lambda) :
    typein (LT.lt : Lambda → Lambda → Prop) b < (ℵ_ 3 : Cardinal.{0}).ord := by
  have h := typein_lt_type (LT.lt : Lambda → Lambda → Prop) b
  unfold Lambda at h
  rwa [type_toType] at h

noncomputable def atOrdinal (b : Lambda) : OrdInH := by
  have s := Cardinal.lt_ord.mp (index_lt b)
  exact ⟨ord _ (Order.lt_succ_iff.mp (s.trans_eq succ_two.symm)), ord_valid⟩

theorem atOrdinal_bij : Function.Bijective atOrdinal := by
  constructor
  · intro a b h
    have eq := congrArg (fun t : OrdInH => t.val.val) h
    exact typein_injective (LT.lt : Lambda → Lambda → Prop) (toZFSet_injective eq)
  · rintro ⟨x,hx⟩
    obtain ⟨a,sa,rfl⟩ := ordinal_rep hx
    have lt : a < typeLT Lambda := by
      unfold Lambda
      rw [type_toType,lt_ord,← succ_two,Order.lt_succ_iff]
      exact sa
    obtain ⟨b,rfl⟩ := typein_surj _ lt
    exact ⟨b,rfl⟩

noncomputable def ordinals : Lambda ≃ OrdInH := Equiv.ofBijective atOrdinal atOrdinal_bij

theorem ordinals_mem (a b : Lambda) : mem (ordinals a).val (ordinals b).val ↔ a < b :=
  toZFSet_mem_toZFSet_iff.trans (typein_lt_typein (LT.lt : Lambda → Lambda → Prop))

theorem fresh_iff :
    (∀ X, ∃ x, Checks.Subset mem x O ∧ ¬ mem x X) ↔ Challenge.Outside := by
  rw [Challenge.outside_iff]
  refine ⟨lower, ?_⟩
  intro big X
  by_contra! bad
  let e : RealCode → El X := fun x => ⟨_, bad _ (reals x).property⟩
  have inj : Function.Injective e := by
    intro x y h
    exact reals.injective (Subtype.ext (congrArg (fun z : El X => z.val) h))
  have le : #RealCode ≤ #(Idx X) :=
    mk_le_of_injective ((index X).symm.injective.comp inj)
  have small' : #RealCode < ℵ_ 3 :=
    le.trans_lt ((below_aleph3 _).mp (small X))
  rw [show #RealCode = 𝔠 from mk_set_nat] at small'
  exact small'.not_ge big

variable (F : Matrix Outer.Input)

/-- The meaning of the certificate formula at the genuine arguments. -/
def relation (b : Lambda) (x : RealCode) : Prop :=
  ∃ w, F.eval mem (Outer.args M K (ordinals b).val (reals x).val w)

theorem graph_iff (b : Lambda) (x : RealCode) :
    relation F b x ↔ ∃ w, Outer.Graph F mem O M K (ordinals b).val (reals x).val w :=
  ⟨fun ⟨w,h⟩ => ⟨w,(ordinals b).property,(reals x).property,h⟩,
   fun ⟨w,h⟩ => ⟨w,h.2.2⟩⟩

theorem interpret :
    (Outer.sigma F).holds mem ↔ Paired.Clauses (relation F) := by
  rw [sigma_iff]
  constructor
  · intro c
    refine ⟨fresh_iff.mp c.fresh, ?_, ?_, ?_⟩
    · intro b
      obtain ⟨x,w,h⟩ := c.total _ (ordinals b).property
      obtain ⟨u,hu⟩ := reals.surjective ⟨x,h.2.1⟩
      exact ⟨u,w,by rw [hu]; exact h.2.2⟩
    · intro x
      obtain ⟨a,w,h⟩ := c.cover _ (reals x).property
      obtain ⟨b,hb⟩ := ordinals.surjective ⟨a,h.1⟩
      exact ⟨b,w,by rw [hb]; exact h.2.2⟩
    · intro b x y hx hy
      obtain ⟨u,hu⟩ := (graph_iff F _ _).mp hx
      obtain ⟨v,hv⟩ := (graph_iff F _ _).mp hy
      exact reals.injective (Subtype.ext (c.unique _ _ _ _ _ hu hv))
  · intro c
    refine ⟨fresh_iff.mpr c.lower, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨b,hb⟩ := ordinals.surjective ⟨a,ha⟩
      obtain ⟨x,hx⟩ := c.total b
      have h := (graph_iff F b x).mp hx
      rw [hb] at h
      exact ⟨_,h⟩
    · intro u hu
      obtain ⟨x,hx⟩ := reals.surjective ⟨u,hu⟩
      obtain ⟨b,hb⟩ := c.covers x
      have h := (graph_iff F b x).mp hb
      rw [hx] at h
      exact ⟨_,h⟩
    · intro a u v w z h k
      obtain ⟨b,hb⟩ := ordinals.surjective ⟨a,h.1⟩
      obtain ⟨x,hx⟩ := reals.surjective ⟨u,h.2.1⟩
      obtain ⟨y,hy⟩ := reals.surjective ⟨v,k.2.1⟩
      have eq := c.unique b x y ⟨w,by rw [hb,hx]; exact h.2.2⟩ ⟨z,by rw [hb,hy]; exact k.2.2⟩
      exact congrArg Subtype.val (hx.symm.trans ((congrArg reals eq).trans hy))

/-- Exact remaining semantic inputs to the paired-bit assembly. In particular
the certificate-correctness hypothesis must be proved for a concrete F. -/
theorem holds_of_enumeration (pack : Mu × Bool ↪ Mu)
    (D : Set Mu → Lambda → RealCode → Prop) (key : Set Mu)
    (certificate : ∀ b x, relation F b x ↔ Paired.F pack D b x)
    (bits : {i | Test.E i} = Paired.target pack key)
    (size : (ℵ_ 3 : Cardinal.{0}) ≤ 𝔠) (r : Lambda → RealCode)
    (onto : Function.Surjective r) (read : ∀ b x, D key b x ↔ x = r b) :
    (Outer.sigma F).holds mem := by
  apply (interpret F).mpr
  have eq : relation F = Paired.F pack D := by
    funext b x
    exact propext (certificate b x)
  rw [eq]
  exact Paired.of_enumeration pack D bits size r onto read

end Continuum.Hereditary
