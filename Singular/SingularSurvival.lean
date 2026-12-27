import SingularMeasureComplete
/-! After any set forcing, ordinals with a certified Boolean measure are
unbounded if the ground has a proper class of measurables. -/
noncomputable section
open scoped Flypitch bSet
namespace Singular.LiftMeasure
open Continuum SmallName Internal Value Cardinal Preparation Obstructions
variable {δ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P]

structure Lifted (δ : Cardinal.{0}) (U : Obj P) : Prop where
  unct : ℵ₀ < δ
  cardinal : Preserved P δ
  typed : ∀ x p, (x ∈ᴮ U).atCond p →
    (x ∈ᴮ bSet.bv_powerset (ground P δ.ord)).atCond p
  represent : ∀ x p, (x ∈ᴮ bSet.bv_powerset (ground P δ.ord)).atCond p →
    (x =ᴮ (coords δ P).write ((coords δ P).trace x)).atCond p
  trace : ∀ f, (coords δ P).trace ((coords δ P).write f) = f
  whole : ((coords δ P).write (fun _ => ⊤) ∈ᴮ U) = ⊤
  empty : ((coords δ P).write (fun _ => ⊥) ∈ᴮ U) = ⊥
  upward : ∀ x y p, (y ∈ᴮ bSet.bv_powerset (ground P δ.ord)).atCond p →
    (x ⊆ᴮ y).atCond p → (x ∈ᴮ U).atCond p → (y ∈ᴮ U).atCond p
  free : ∀ x, ((coords δ P).write (fun i => Value.const P (i = x)) ∈ᴮ U) = ⊥
  ultra : ∀ f, ((coords δ P).write (fun i => (f i)ᶜ) ∈ᴮ U) =
    ((coords δ P).write f ∈ᴮ U)ᶜ
  meets : ∀ {J : Type}, #J < δ → ∀ f : J → Carrier δ → Value P,
    ((coords δ P).write (fun i => ⨅ j, f j i) ∈ᴮ U) = ⨅ j, ((coords δ P).write (f j) ∈ᴮ U)
  complete : ∀ α : Ordinal.{0}, α < δ.ord → ∀ f : Obj P, ∀ p,
    FamilyAt U (fun i : α.ToType => fun x => bSet.pair (ground P i.toOrd.val) x ∈ᴮ f) p →
    ∃ y, (y ∈ᴮ U).atCond p ∧ Intersects δ
      (fun i : α.ToType => fun x => bSet.pair (ground P i.toOrd.val) x ∈ᴮ f) y p

theorem afterSmall (h : Measurable δ) (small : #P < δ) : ∃ U : Obj P, Lifted δ U := by
  obtain ⟨l,V,g,c⟩ := h
  let m : Measure δ := ⟨l,V,g,c⟩
  exact ⟨lifted m small,l,preserved l.le small,fun _ _ => typed m small,
    fun _ _ => written,(coords δ P).trace_write,everywhere m small,nowhere m small,
    fun _ _ _ => upward m small,single m small,complement m small,
    fun b f => intersection m small b f,actualFamily m small⟩

def UnboundedAfter (P : Type) [Preorder P] [Nonempty P] :=
  ∀ x : Obj P, ∀ p, OrdAt x p → dense p fun q =>
    ∃ δ : Cardinal.{0}, (x ∈ᴮ ground P δ.ord).atCond q ∧ ∃ U : Obj P, Lifted δ U

theorem survives (h : Unbounded) (P : Type) [Preorder P] [Nonempty P] :
    Fol.all_forced_in ⊤ (_root_.V (Value P)) ZFC ∧ UnboundedAfter P := by
  refine ⟨SmallName.models _,?_⟩
  intro x p m q k
  obtain ⟨r,l,α,a⟩ := Iteration.Prescribe.decide_ordinal x q
    ((Internal.ordinal_iff ..).mp (Value.down _ k ((Internal.ordinal_iff ..).mpr m)))
  obtain ⟨δ,b,t⟩ := h (max α.card (#P))
  obtain ⟨u,v⟩ := max_lt_iff.mp b
  exact ⟨r,l,δ,mem_subst (eq_flip a) (eq_refl _ _) (mem_lt (lt_ord.mpr u) _),afterSmall t v⟩

end Singular.LiftMeasure
end
