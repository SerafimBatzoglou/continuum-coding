import Continuum.RelativeClubs

/-! # Local bounds on partial decisions at a regular cardinal in an extension -/

noncomputable section
namespace Continuum.StationaryName
open Cardinal Value Set

variable {κ : Cardinal.{0}} {P I : Type} [Preorder P]

/-- A partial name can be left undefined on some cones. Only compatibility
of its decisions is needed. Complete the graph by a constant there. -/
theorem RegularIn.bound (h : RegularIn κ P) (o : Index κ) (lt : #I < κ)
    (D : I → Index κ → P → Prop)
    (one : ∀ i a b p q, D i a p → D i b q → Compatible p q → a = b) (p : P) :
    ∃ q ≤ p, ∃ u : Index κ, ∀ i a r, Compatible q r → D i a r → a < u := by
  obtain ⟨e⟩ : Nonempty (Index #I ≃ I) := Cardinal.eq.mp (mk_ord_toType _)
  let E (i : I) (a : Index κ) (q : P) :=
    (∃ r, q ≤ r ∧ D i a r) ∨ (a = o ∧ ∀ r, Compatible q r → ¬ ∃ b, D i b r)
  have down (i a) {s q : P} (l : s ≤ q) : E i a q → E i a s := by
    rintro (⟨r,k,t⟩|⟨rfl,t⟩)
    · exact .inl ⟨r,l.trans k,t⟩
    · exact .inr ⟨rfl,fun r ⟨x,u,v⟩ => t r ⟨x,u.trans l,v⟩⟩
  let F (i : Index #I) (a : Index κ) := close (E (e i) a)
  have total (i : Index #I) : (⨆ a, F i a).atCond p := by
    apply (some_at ..).mpr
    intro q _
    suffices ∃ s ≤ q, ∃ a, E (e i) a s by
      obtain ⟨s,k,a,u⟩ := this
      exact ⟨s,k,a,fun t m => ⟨t,le_rfl,down _ _ m u⟩⟩
    by_cases g : ∃ r, Compatible q r ∧ ∃ a, D (e i) a r
    · obtain ⟨r,⟨s,k,l⟩,a,t⟩ := g
      exact ⟨s,k,a,.inl ⟨r,l,t⟩⟩
    · exact ⟨q,le_rfl,o,.inr ⟨rfl,fun r c m => g ⟨r,c,m⟩⟩⟩
  have single (q : P) (_ : q ≤ p) (i a b) (x : (F i a).atCond q)
      (y : (F i b).atCond q) : a = b := by
    obtain ⟨s,k,u⟩ := x q le_rfl
    obtain ⟨t,l,v⟩ := y s k
    rcases down _ _ l u with ⟨r,j,m⟩ | ⟨g,c⟩ <;>
      rcases v with ⟨w,n,z⟩ | ⟨f,d⟩
    · exact one _ _ _ _ _ m z ⟨t,j,n⟩
    · exact (d _ ⟨t,le_rfl,j⟩ ⟨_,m⟩).elim
    · exact (c _ ⟨t,le_rfl,n⟩ ⟨_,z⟩).elim
    · exact g.trans f.symm
  by_contra! bad
  apply h (#I).ord (ord_lt_ord.mpr lt) p F total single
  intro j
  apply (some_at ..).mpr
  intro q l
  obtain ⟨i,a,r,⟨s,d,k⟩,m,n⟩ := bad q l j
  obtain ⟨i,rfl⟩ := e.surjective i
  refine ⟨s,d,i,(some_at ..).mpr ?_⟩
  intro t z
  exact ⟨t,le_rfl,⟨a,n⟩,fun w v => ⟨w,le_rfl,.inl ⟨r,v.trans (z.trans k),m⟩⟩⟩

end Continuum.StationaryName
end
