import SingularBlocksResult
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal
open Continuum Cardinal Value Set
variable {P R I : Type} [Preorder P] [Preorder R] {π : Projection R P}
    {r : R} {p : P} {ρ : Cardinal.{0}}


/-- A possible disagreement can be bounded locally in the first forcing. -/
theorem localBound (cc : π.QuotientCC ρ)
    (F : Continuum.Index ρ → R → Prop) (agree : ∀ t ≤ r, ∃ u ≤ t, ∃ i, F i u)
    (p : P) :
    ∃ q ≤ p, ∃ a, ∀ t ≤ r, π.proj t ≤ q →
      ∃ v ≤ t, ∃ u ≥ v, ∃ i < a, F i u := by
  classical
  let A := {t | t ≤ r ∧ ∃ i, F i t}
  obtain ⟨S,sub,anti,pred⟩ := antichain A
  choose k d using fun t : S => (sub t.property).2
  let X (i : Continuum.Index ρ) (x : R) : Value P :=
    cone (π.proj x) ⊓ Value.const P (∃ s : S, x = s.val ∧ i = k s)
  obtain ⟨q,l,a,u⟩ := cc p X (fun _ _ _ _ g => g.1) (by
    intro v _ i j ne x y hx hy z g h _
    obtain ⟨s,rfl,rfl⟩ := hx.2
    obtain ⟨t,rfl,rfl⟩ := hy.2
    exact anti s.property t.property (fun e => ne (congrArg k (Subtype.ext e))) ⟨z,g,h⟩)
  refine ⟨q,l,a,?_⟩
  intro t h b
  obtain ⟨w,m,f⟩ := agree t h
  obtain ⟨x,c,v,e,j⟩ := pred w ⟨m.trans h,f⟩
  have ll := e.trans m
  let s : S := ⟨x,c⟩
  have z : (X (k s) x).atCond (π.proj v) :=
    ⟨fun _ t => ⟨_,le_rfl,t.trans (π.mono j)⟩,s,rfl,rfl⟩
  exact ⟨v,ll,x,j,k s,u _ ((π.mono ll).trans b) _ _ z,d s⟩

theorem bounded (cc : π.QuotientCC ℵ₁)
    (cl : SingularProduct.Through ℵ₀ P)
    (F : I → Continuum.Index ℵ₁ → R → Prop) (sz : #I ≤ ℵ₀)
    (agree : ∀ j, ∀ t ≤ r, ∃ u ≤ t, ∃ i, F j i u)
    (p : P) :
    ∃ q ≤ p, ∃ a, ∀ j, ∀ t ≤ r, π.proj t ≤ q →
      ∃ v ≤ t, ∃ u ≥ v, ∃ i < a, F j i u := by
  let E (j : I) (q : P) := ∃ a, ∀ t ≤ r, π.proj t ≤ q →
    ∃ v ≤ t, ∃ u ≥ v, ∃ i < a, F j i u
  obtain ⟨q,l,h⟩ := SingularProduct.meet cl le_rfl sz p E
    (fun j t _ => localBound cc _ (agree j) t)
    (fun _ _ _ m g => ⟨g.choose,fun t k b => g.choose_spec t k (b.trans m)⟩)
  choose a z using h
  have reg : RegularHeight ℵ₁ := ⟨isRegular_aleph_one,aleph0_lt_aleph_one⟩
  obtain ⟨b,y⟩ := reg.strict_bound (sz.trans_lt reg.unct) a
  refine ⟨q,l,b,?_⟩
  intro j t k m
  obtain ⟨v,d,u,e,i,f,g⟩ := z j t k m
  exact ⟨v,d,u,e,i,f.trans (y j),g⟩

end Singular.Signal
end
