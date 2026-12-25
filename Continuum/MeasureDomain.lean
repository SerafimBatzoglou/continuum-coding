import Continuum.TowerOrders

/-! # The full domain of the normal measure after small forcing -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Large
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q : P} {δ ζ : Cardinal.{0}}
  {x y A B : Obj P}


theorem comprehend_at {F : Obj P → Value P} (ext : B_ext F) :
    (x ∈ᴮ comprehend F y).atCond p ↔ (x ∈ᴮ y).atCond p ∧ (F x).atCond p := by
  rw [← le_cone,mem_comprehend_iff₂ _ _ ext,le_cone]
  refine ⟨fun h => Value.regular (x ∈ᴮ y ⊓ F x) ?_,fun ⟨a,b⟩ => pick_at x ⟨a,eq_refl _ _,b⟩⟩
  intro r l
  obtain ⟨s,d,z,m,e,t⟩ := (some_at ..).mp h r l
  exact ⟨s,d,mem_subst (eq_flip e) (eq_refl _ _) m,ext _ _ s ⟨eq_flip e,t⟩⟩

def belowSize (δ : Cardinal.{0}) (x : Obj P) :=
  ⨆ a : Set.Iio δ.ord, SmallName.Internal.compare x (ground P a.val)

theorem belowSize_ext : B_ext (belowSize (P := P) δ) := by
  intro x y p h
  apply (some_at ..).mpr
  intro q d
  obtain ⟨r,b,i,t⟩ := (some_at ..).mp h.2 q d
  refine ⟨r,b,i,(some_at ..).mpr ?_⟩
  intro s k
  obtain ⟨u,j,f,a⟩ := (some_at ..).mp t s k
  exact ⟨u,j,f,FiniteHeight.Template.Boolean.inj_subst
    (Value.down _ (j.trans (k.trans (b.trans d))) h.1) (eq_refl _ _) a⟩

def fullDomain (δ ζ : Cardinal.{0}) (P : Type) [Preorder P] [Nonempty P] : Obj P :=
  comprehend (belowSize (P := P) δ) (bv_powerset (ground P ζ.ord))

theorem full_iff :
    (x ∈ᴮ fullDomain δ ζ P).atCond p ↔ (x ⊆ᴮ ground P ζ.ord).atCond p ∧
      (belowSize δ x).atCond p := by
  rw [fullDomain,comprehend_at belowSize_ext,← le_cone,mem_powerset_iff,le_cone]

def old (P : Type) [Preorder P] [Nonempty P] (d : Domain δ ζ) : Obj P :=
  family fun i : d.val => slot P i.val

theorem old_slot (i : Index ζ) (d : Domain δ ζ) (p : P) :
    (slot P i ∈ᴮ old P d).atCond p ↔ i ∈ d.val := by
  rw [old,family_mem]
  constructor
  · intro h
    obtain ⟨_,_,j,e⟩ := h p le_rfl
    exact (slot_eq e).symm ▸ j.property
  · exact fun h q _ => ⟨q,le_rfl,⟨i,h⟩,eq_refl _ _⟩

theorem old_mem (d : Domain δ ζ) (p : P) : (old P d ∈ᴮ fullDomain δ ζ P).atCond p := by
  rw [full_iff]
  constructor
  · rw [subset_unfold',all_at]
    intro x
    apply (imp_at ..).mpr
    intro q _ h
    rw [slots]
    exact FiniteHeight.Values.include_range _ Subtype.val (fun _ => rfl) h
  · have l := ord_strictMono d.property
    obtain ⟨f,h⟩ := family_cover (fun i : d.val => slot P i.val) (le_refl (#d.val)) p
    apply (some_at ..).mpr
    intro q d'
    refine ⟨q,le_rfl,⟨_,l⟩,?_⟩
    apply (some_at ..).mpr
    intro r k
    exact ⟨r,le_rfl,f,Value.down _ (k.trans d') ((cover_iff _ _ (#d.val) p).mpr h)⟩

end Continuum.Large
end
