import Continuum.SplitAssertion

/-! # The additional forcing remains Knaster for new sequences -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Limits
open Cardinal Set Value SmallName SmallName.Coordinates
open BooleanTest.Game (pick_at)
variable {P R : Type} [Preorder P] [Preorder R] {p : P}

/-- An unbounded family of decisions survives on some cone. -/
theorem often (ccc : CCC P) {S : Set Mu} (big : ℵ₁ ≤ #S)
    (g : S → P) (l : ∀ i, g i ≤ p) :
    ∃ q ≤ p, ∀ r ≤ q, ∀ a : Mu, ∃ i : S, a ≤ i.val ∧ Compatible r (g i) := by
  by_contra! bad
  let D := {q | ∃ a : Mu, ∀ i : S, a ≤ i.val → ¬ Compatible q (g i)}
  obtain ⟨T,sub,anti,pred⟩ := antichain D
  choose a ha using (show ∀ t : T, ∃ a : Mu, ∀ i : S, a ≤ i.val → ¬ Compatible t.val (g i)
    from fun t => sub t.property)
  obtain ⟨b,h⟩ := regular_mu.strict_bound ((ChainCondition.ccc_iff.mpr ccc).thin anti) a
  have lt (i : S) : i.val < b := by
    obtain ⟨r,d,m⟩ := bad (g i) (l i)
    obtain ⟨t,k,s,u,v⟩ := pred r m
    exact lt_of_not_ge (fun e => ha ⟨t,k⟩ i ((h ⟨t,k⟩).le.trans e) ⟨s,v,u.trans d⟩)
  exact (Index.small b).not_ge (big.trans (mk_le_of_injective
    (f := fun i : S => (⟨i,lt i⟩ : Iio b)) fun _ _ e => Subtype.ext (congrArg (fun u : Iio b => u.val) e)))

def sequence (f : Mu → R → Value P) :=
  (⨅ i, ⨆ x, f i x) ⊓ ⨅ i, ⨅ x, ⨅ y, (f i x ⊓ f i y)ᶜ ⊔ Value.const P (x = y)

def linked (f : Mu → R → Value P) (t : Mu → Value P) :=
  (⨅ a, ⨆ i : Ici a, t i.val) ⊓ ⨅ i, ⨅ j, ⨅ x, ⨅ y,
    (t i ⊓ (t j ⊓ (f i x ⊓ f j y)))ᶜ ⊔ Value.const P (Compatible x y)

theorem linked_below (ccc : CCC P) (kn : PairKnaster ℵ₁ R)
    {f : Mu → R → Value P} (h : (sequence f).atCond p) :
    ∃ q ≤ p, ∃ t, (linked f t).atCond q := by
  simp only [sequence,inf_at,all_at,imp_at,and_imp] at h
  choose g l x read using fun i => (some_at ..).mp (h.1 i) p le_rfl
  obtain ⟨S,big,co⟩ := kn x (mk_ord_toType _).ge
  obtain ⟨q,k,m⟩ := often ccc big (fun i => g i.val) (fun i => l i.val)
  let t (i : Mu) := Value.const P (i ∈ S) ⊓ f i (x i)
  refine ⟨q,k,t,?_⟩
  simp only [linked,inf_at,all_at,imp_at,t,and_imp]
  constructor
  · intro a
    apply (some_at ..).mpr
    intro r d
    obtain ⟨i,e,s,u,v⟩ := m r d a
    exact ⟨s,u,⟨i.val,e⟩,i.property,Value.down _ v (read i.val)⟩
  · intro i j a b r d u v y z w t'
    rw [h.2 _ _ _ r (d.trans k) w v,h.2 _ _ _ r (d.trans k) t' z]
    exact co i u j y

variable [Nonempty P]

def knasterValue (C : Coordinates P R) :=
  ((BooleanTest.Full.colors P).binary C fun f =>
    sequence f ⊓ ((BooleanTest.Full.colors P).existsRel (linked f))ᶜ)ᶜ

theorem knaster_forced (ccc : CCC P) (kn : PairKnaster ℵ₁ R) (C : Coordinates P R) :
    knasterValue C = ⊤ := by
  rw [knasterValue,binary_eq]
  apply top_unique
  intro p _ q _ g
  obtain ⟨r,_,f,h,b⟩ := (some_at ..).mp g q le_rfl
  obtain ⟨s,d,t,a⟩ := linked_below ccc kn h
  rw [existsRel_eq] at b
  exact b s d (pick_at t a)

end Continuum.Limits
end
