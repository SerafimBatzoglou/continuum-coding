import SingularMeasureName
/-! Completeness for internally indexed families. The graph may use arbitrary
Boolean names at each index and need only be functional below the condition. -/
noncomputable section
open scoped Flypitch bSet
namespace Singular.LiftMeasure
open Continuum SmallName Internal Value Cardinal
variable {δ : Cardinal.{0}} {P J : Type} [Preorder P] [Nonempty P]
  (m : Measure δ) (small : #P < δ)
  {p : P} {x y : Obj P} {U : Obj P} {F : J → Obj P → Value P}

structure FamilyAt (U : Obj P) (F : J → Obj P → Value P) (p : P) : Prop where
  total : ∀ j, (⨆ x, F j x).atCond p
  single : ∀ j x y q, q ≤ p → (F j x).atCond q → (F j y).atCond q → (x =ᴮ y).atCond q
  inside : ∀ j x q, q ≤ p → (F j x).atCond q → (x ∈ᴮ U).atCond q

def entry (δ : Cardinal.{0}) (F : J → Obj P → Value P) (j : J) (i : Carrier δ) :=
  ⨅ x : Obj P, (F j x)ᶜ ⊔ (coords δ P).trace x i

theorem entryAt {q : P} (b : q ≤ p) (a : FamilyAt (lifted m small) F p)
    (j : J) (x : Obj P) (t : (F j x).atCond q) (i : Carrier δ)
    (s : P) (l : s ≤ q) :
    (entry δ F j i).atCond s ↔ ((coords δ P).trace x i).atCond s := by
  rw [entry,all_at]
  constructor
  · exact fun h => (imp_at ..).mp (h x) _ le_rfl (Value.down _ l t)
  · intro k y
    apply (imp_at ..).mpr
    intro r u z
    have eq := a.single j x y r (u.trans (l.trans b)) (Value.down _ (u.trans l) t) z
    exact mem_subst (eq_refl _ _) eq (Value.down _ u k)

theorem rowLarge (a : FamilyAt (lifted m small) F p) (j : J) :
    ((coords δ P).write (entry δ F j) ∈ᴮ lifted m small).atCond p := by
  apply Value.regular
  intro q k
  obtain ⟨r,l,x,t⟩ := (some_at ..).mp (a.total j) q k
  have u := a.inside j x r (l.trans k) t
  have eq := (coords δ P).reconstruct (entry δ F j) (x := x) (p := r) (by
    have sub := typed m small u
    rw [← le_cone,bSet.mem_powerset_iff,le_cone,ground_eq] at sub
    exact sub) (entryAt m small (l.trans k) a j x t)
  exact ⟨r,l,mem_subst eq (eq_refl _ _) u⟩

def Intersects (δ : Cardinal.{0}) (F : J → Obj P → Value P) (y : Obj P) (p : P) :=
  (y ∈ᴮ bSet.bv_powerset (ground P δ.ord)).atCond p ∧
  ∀ i : Carrier δ, ∀ q ≤ p, ((coords δ P).trace y i).atCond q ↔
    ∀ j x, ∀ r ≤ q, (F j x).atCond r → ((coords δ P).trace x i).atCond r

theorem internalComplete (b : #J < δ) (a : FamilyAt (lifted m small) F p) :
    ∃ y, (y ∈ᴮ lifted m small).atCond p ∧ Intersects δ F y p := by
  let g := fun i => ⨅ j, entry δ F j i
  refine ⟨(coords δ P).write g,?_,power _ _,?_⟩
  · unfold g
    rw [intersection m small b,all_at]
    exact rowLarge m small a
  intro i q _
  rw [SmallName.Coordinates.trace_write]
  simp only [g,entry,all_at,imp_at]

theorem actualFamily (α : Ordinal.{0}) (l : α < δ.ord) (f : Obj P) (p : P)
    (h : FamilyAt (lifted m small)
      (fun i : α.ToType => fun x => bSet.pair (ground P i.toOrd.val) x ∈ᴮ f) p) :
    ∃ y, (y ∈ᴮ lifted m small).atCond p ∧ Intersects δ
      (fun i : α.ToType => fun x => bSet.pair (ground P i.toOrd.val) x ∈ᴮ f) y p :=
  internalComplete m small ((mk_toType α).trans_lt (lt_ord.mp l)) h

end Singular.LiftMeasure
end
