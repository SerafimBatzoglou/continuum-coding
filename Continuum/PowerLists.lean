import Continuum.SetPower

/-! # The internal power set comparison and the lists in the preparation -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName.Internal
open Cardinal Value bSet Preparation

variable {P : Type} [Preorder P] [Nonempty P] {μ κ : Cardinal.{0}}

def upperBound (P : Type) [Preorder P] [Nonempty P] (μ κ : Cardinal.{0}) : Value P :=
  compare (bv_powerset (ground P μ.ord)) (ground P κ.ord)

/-- Different local covers need not agree. Use the cover on each cell of
a maximal antichain and invert it there, reading the subset in each slot. -/
theorem power_lists : upperBound P μ κ = ⊤ ↔ Enumerates P μ κ := by
  refine ⟨?_,compare_upper⟩
  intro h
  let Z := bv_powerset (ground P μ.ord)
  let A := Coordinates.ord P μ.ord
  let S : Set P := {p | ∃ f, CoveredAt κ Z f p}
  have many (p : P) : ∃ q ≤ p, q ∈ S := by
    have e : (upperBound P μ κ).atCond p := by rw [h]; trivial
    obtain ⟨q,k,f,u⟩ := (some_at ..).mp e p le_rfl
    exact ⟨q,k,f,(cover_iff ..).mp u⟩
  obtain ⟨T,sub,anti,pred⟩ := antichain S
  choose f good using (show ∀ t : T, ∃ f, CoveredAt κ Z f t.val from fun t => sub t.property)
  let F (j : Index κ) (i : Index μ) := Value.close fun p =>
    ∃ t : T, p ≤ t.val ∧ ∃ x : Obj P, (x ∈ᴮ Z).atCond p ∧
      (bSet.pair x (slot P j) ∈ᴮ f t).atCond p ∧ (A.point i ∈ᴮ x).atCond p
  refine ⟨F,fun X p => ?_⟩
  obtain ⟨q,l,u⟩ := many p
  obtain ⟨t,ht,r,k,a⟩ := pred q u
  let c : T := ⟨t,ht⟩
  have mem (r : P) : (A.write X ∈ᴮ Z).atCond r := by
    unfold Z
    rw [slots]
    exact A.power X r
  obtain ⟨s,d,j,hit⟩ := (good c).1 _ r a (mem r) r le_rfl
  refine ⟨s,d.trans (k.trans l),j,fun i v b => ?_⟩
  have read : (A.point i ∈ᴮ A.write X) = X i := congrFun (A.trace_write X) i
  rw [← read]
  constructor
  · intro g
    apply Value.regular
    intro w g'
    obtain ⟨y,yw,o,yo,x,m,hx,e⟩ := g w g'
    have ys := yw.trans (g'.trans b)
    have yc := ys.trans (d.trans a)
    have eq : o = c := Subtype.ext (by
      by_contra ne
      exact anti o.property c.property ne ⟨y,yo,yc⟩)
    subst o
    have same := (good c).2 _ _ j y yc m (mem y) hx (Value.down _ ys hit)
    exact ⟨y,yw,mem_subst (eq_refl _ _) same e⟩
  · intro g w e
    exact ⟨w,le_rfl,c,e.trans (b.trans (d.trans a)),_,mem w,
      Value.down _ (e.trans b) hit,Value.down _ e g⟩

end Continuum.SmallName.Internal
end
