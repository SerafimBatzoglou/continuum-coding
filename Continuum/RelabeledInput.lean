import Continuum.TreeRelabel

/-! # Countability of all levels, and the ordinal coding used by Theorem B -/

noncomputable section
namespace Continuum.GroundBranch.System
open Cardinal Iteration FiniteHeight
variable {X : Label → Type} {T : System X}

theorem first_rank : Continuum.Index.rank (Iteration.height firstLevel) = Ordinal.omega0 := by
  simp [Iteration.height,firstLevel]

theorem Normal.small (h : T.Normal) (size : ∀ i, Ordinal.omega0 ≤ Continuum.Index.rank i →
    #(X i) = ℵ₀) (i : Label) : #(X i) ≤ ℵ₀ := by
  rcases lt_or_ge i (height firstLevel) with l|l
  · exact (mk_le_of_surjective (h i _ l)).trans_eq (size _ first_rank.ge)
  apply (size i _).le
  rw [← first_rank]
  exact le_of_not_gt fun g => l.not_gt (Continuum.Index.rank_lt_rank.mp g)

theorem Normal.labels (h : T.Normal) (size : ∀ i, Ordinal.omega0 ≤ Continuum.Index.rank i →
    #(X i) = ℵ₀) : Nonempty ((Σ i, X i) ↪ Label) := by
  have inf := aleph0_le_aleph (1 : Ordinal.{0})
  have card : #Label = ℵ₁ := (mk_ord_toType _).trans Tower.Syntax.first_eq
  apply (le_def _ _).mp
  rw [mk_sigma]
  apply (sum_le_mk_mul_iSup _).trans
  rw [card]
  exact (mul_le_mul' le_rfl (ciSup_le' fun i => (h.small size i).trans inf)).trans_eq
    (mul_eq_self inf)

variable (e : (Σ i, X i) ↪ Label) (ne : ∀ i, Nonempty (X i))

theorem Normal.labeled (h : T.Normal) : (T.labeled e ne).Normal := by
  intro a j l
  obtain ⟨⟨i,x⟩,rfl⟩ := (T.node_bijective e ne).2 a
  obtain ⟨y,d⟩ := h i j l x
  exact ⟨T.node e ne ⟨j,y⟩,(T.node_le e ne _ _).mpr (.inr ⟨l,d⟩),rfl⟩

theorem level_size (T : System X) (i : Label) : #((T.labeled e ne).level i) = #(X i) := by
  have inj : Function.Injective (fun x : X i => e ⟨i,x⟩) := by
    intro x y k
    exact eq_of_heq (Sigma.mk.inj (e.injective k)).2
  simpa only [labeled,Cardinal.lift_id] using mk_range_eq_of_injective inj

/-- Work in the product model. The equivalence labels every original
node and identifies the exact forcing order, including the nodes at
finite heights. The numbered dense order can then use just the
infinite levels. -/
theorem Normal.input (h : T.Normal) (ne : ∀ i, Nonempty (X i))
    (size : ∀ i, Ordinal.omega0 ≤ Continuum.Index.rank i → #(X i) = ℵ₀) :
    ∃ (L : Tower.Tree 1) (f : (Σ i, X i) ≃ L.Node),
      (∀ u, (f u).height = u.1) ∧
      (∀ v u, f v ≤ f u ↔ v = u ∨ T.Extends v u) ∧
      ∃ N : TreeInput Unit, N.Z = Tower.Eval.bits L := by
  obtain ⟨a⟩ := h.labels size
  refine ⟨T.labeled a ne,Equiv.ofBijective _ (T.node_bijective a ne),
    fun _ => rfl,T.node_le a ne,(TreeInput.unit_iff _).mpr ⟨h.labeled a ne,?_⟩⟩
  intro i l
  rw [T.level_size]
  apply size i
  rw [← first_rank]
  exact le_of_not_gt fun k => l.not_gt (Continuum.Index.rank_lt_rank.mp k)

end Continuum.GroundBranch.System
end
