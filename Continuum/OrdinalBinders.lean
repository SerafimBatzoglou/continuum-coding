import Continuum.WitnessTest

/-! # Evaluating the quantified slots of the compiled test by ordinals -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName
open Cardinal Value Language bSet Internal
open Language.Matrix (add)

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α β : Type} {p : P}

namespace Compiled

variable {I : Type} {a : Ordinal.{0}}

structure Enumeration (a : Ordinal.{0}) (e : I → Obj P) : Prop where
  onto : ∃ f : I → a.ToType, Function.Surjective f ∧ ∀ i, below P a (f i) = e i
  size : a.card ≤ ℵ_ 2

theorem ordinals (P : Type) [Preorder P] [Nonempty P] (sz : a.card ≤ ℵ_ 2) :
    Enumeration a (below P a) :=
  ⟨⟨id,Function.surjective_id,fun _ => rfl⟩,sz⟩

theorem naturals (P : Type) [Preorder P] [Nonempty P] :
    Enumeration Ordinal.omega0 (fun i : ℕ => ground P i) := by
  let f : ℕ → Ordinal.omega0.ToType := fun i =>
    Ordinal.ToType.mk ⟨i,Ordinal.natCast_lt_omega0 i⟩
  refine ⟨⟨f,?_,?_⟩,Ordinal.card_omega0.le.trans (aleph0_le_aleph _)⟩
  · intro i
    obtain ⟨n,h⟩ := Ordinal.lt_omega0.mp i.toOrd.property
    refine ⟨n,Ordinal.ToType.mk.symm.injective (Subtype.ext ?_)⟩
    simpa only [f,OrderIso.symm_apply_apply] using h.symm
  · intro i
    simp only [f,below,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply]

theorem mu (P : Type) [Preorder P] [Nonempty P] :
    Enumeration (ℵ₁ : Cardinal.{0}).ord (below P (ℵ₁ : Cardinal.{0}).ord) :=
  ordinals P ((card_ord _).le.trans Packing.mk_le)

theorem kap (P : Type) [Preorder P] [Nonempty P] :
    Enumeration (ℵ_ 2).ord (below P (ℵ_ 2).ord) := ordinals P (card_ord _).le

variable {e : I → Obj P} (d : Enumeration a e)
    (v : α → Obj P) (b : α)

include d

theorem ball (f : Language.Matrix (Option α)) (h : v b = ground P a) :
    truth (.all b f) v = ⨅ i, truth f (add v (e i)) := by
  obtain ⟨g,s,u⟩ := d.onto
  rw [truth_all_family _ _ _ _ (h.trans (ground_eq ..)),← s.iInf_comp]
  simp only [u]

theorem bex (f : Language.Matrix (Option α)) (h : v b = ground P a) :
    truth (Language.Matrix.ex b f) v = ⨆ i, truth f (add v (e i)) := by
  obtain ⟨g,s,u⟩ := d.onto
  rw [truth_ex _ _ _ _ (h.trans (ground_eq ..)),← s.iSup_comp]
  simp only [u]

theorem each (cap : Collects (ℵ_ 2) P) (f : Existential (Option α)) (h : v b = ground P a) :
    cert (ℵ_ 2) v (.all b f) = ⨅ i, cert (ℵ_ 2) (add v (e i)) f := by
  obtain ⟨g,s,u⟩ := d.onto
  have inf := aleph0_le_aleph (2 : Ordinal.{0})
  have m : Packed (ℵ_ 2) (v b) := by rw [h]; exact Packed.ground_packed inf a d.size
  rw [cert_all_family _ inf cap _ _ _ (h.trans (ground_eq ..)) m,← s.iInf_comp]
  simp only [u]

theorem someOf (f : Existential (Option α)) (h : v b = ground P a) :
    cert (ℵ_ 2) v (.ex ((Existential.fromBounded (.mem none (some b))).and f)) =
      ⨆ i, cert (ℵ_ 2) (add v (e i)) f := by
  obtain ⟨g,s,u⟩ := d.onto
  have inf := aleph0_le_aleph (2 : Ordinal.{0})
  have m : Packed (ℵ_ 2) (v b) := by rw [h]; exact Packed.ground_packed inf a d.size
  rw [cert_someOf _ inf _ _ _ (h.trans (ground_eq ..)) m,← s.iSup_comp]
  simp only [u]

omit d

theorem nat_eq (i j : ℕ) : (ground P i =ᴮ ground P j) = Value.const P (i = j) :=
  Value.ext fun p => ⟨fun h => Nat.cast_injective (point_value h),
    fun e => (show i = j from e) ▸ eq_refl _ p⟩

theorem slot_eq (i j : a.ToType) : (below P a i =ᴮ below P a j) = Value.const P (i = j) :=
  Value.ext fun p => ⟨fun h => (Coordinates.ord P a).apart h,
    fun e => (show i = j from e) ▸ eq_refl _ p⟩

theorem slot_mem (i j : a.ToType) : (below P a i ∈ᴮ below P a j) = Value.const P (i < j) :=
  Value.ext fun p => ⟨fun h => lt_of_mem h,fun e => mem_lt e p⟩

theorem t_and (f g : Language.Matrix α) : truth (f.and g) v = truth f v ⊓ truth g v := by
  rw [truth]

theorem t_neg (f : Language.Matrix α) : truth f.neg v = (truth f v)ᶜ := by rw [truth]

theorem t_eq (i j : α) : truth (.eq i j) v = v i =ᴮ v j := by rw [truth]

theorem t_mem (i j : α) : truth (.mem i j) v = v i ∈ᴮ v j := by rw [truth]

omit [Nonempty P]
theorem const_neg (u : Prop) : (Value.const P u)ᶜ = Value.const P (¬u) :=
  Value.ext fun p => ⟨fun h => h p le_rfl,fun h _ _ => h⟩

theorem const_and (u w : Prop) : Value.const P u ⊓ Value.const P w = Value.const P (u ∧ w) :=
  Value.ext fun _ => Iff.rfl

end Compiled

end Continuum.SmallName
end
