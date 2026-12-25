import Continuum.AdjustmentLists

/-! # Diagonal subsets and internal injections after the collapses -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {m n : ℕ}

variable [Nonempty P]

def Hits.coverGraph (h : Hits P κ I) (g : I → Obj P) : Obj P :=
  bSet.mk (I × Index κ) (fun z => bSet.pair (g z.1) (slot P z.2)) (fun z => h.R z.2 z.1)

theorem Hits.covers (h : Hits P κ I) (g : I → Obj P) (p : P) :
    CoveredAt κ (family g) (h.coverGraph g) p := by
  let f := h.coverGraph g
  constructor
  · intro x q _ m r l
    obtain ⟨s,k,i,e⟩ := (family_mem ..).mp m r l
    obtain ⟨v,b,j,t⟩ := h.onto i s
    exact ⟨v,b.trans k,j,mem_subst (pair_of_eq (eq_flip (Value.down _ b e)) (eq_refl _ _))
      (eq_refl _ _) (entry_mem f (i,j) t)⟩
  · intro x y j q _ _ _ a b
    apply Value.regular
    intro r l
    obtain ⟨s,k,⟨i,u⟩,t,e⟩ := (raw_member ..).mp a r l
    obtain ⟨v,d,⟨i',u'⟩,t',e'⟩ := (raw_member ..).mp b s (k.trans l)
    obtain ⟨a₁,a₂⟩ := pair_eq e
    obtain ⟨b₁,b₂⟩ := pair_eq e'
    have ju : j = u := slot_eq a₂
    have ju' : j = u' := slot_eq b₂
    subst u u'
    have ii : i = i' := h.single j i i' v (Value.down _ d t) t'
    subst i'
    exact ⟨v,d.trans k,eq_trans (Value.down _ d a₁) (eq_flip b₁)⟩

theorem Hits.cover (h : Hits P κ I) (g : I → Obj P) (p : P) :
    ∃ f, CoveredAt κ (family g) f p :=
  ⟨_,h.covers g p⟩

def Separated {J T : Type} (C : J → T → Value P) :=
  ∀ j k p, (∀ x, Iteration.Final.Same p (C j x) (C k x)) → j = k

omit [Nonempty P] in
theorem diagonal_codes (h : ∀ j : Index μ, Nonempty (Hits P κ (Set.Iio j))) :
    ∃ F : Index μ → Index κ → Value P, Separated F := by
  let H (j) := Classical.choice (h j)
  let op (j : Index μ) (g : ∀ i : Index μ, i < j → Index κ → Value P) (k : Index κ) :=
    (H j).select (fun i => (g _ i.property k)ᶜ) k
  let F := wellFounded_lt.fix (C := fun _ : Index μ => Index κ → Value P) op
  have step (j) : F j = op j (fun i _ => F i) := WellFounded.fix_eq _ _ _
  have sep (j i : Index μ) (p : P) (e : ∀ x, Iteration.Final.Same p (F j x) (F i x)) :
      ¬ i < j := by
    intro lt
    obtain ⟨q,l,k,t⟩ := (H j).onto ⟨i,lt⟩ p
    have diff (r) (d : r ≤ q) : (F j k).atCond r ↔ ((F i k)ᶜ).atCond r := by
      rw [step j]
      exact (H j).eval (Value.down _ d t) _
    have eq (r) (d : r ≤ q) := e k r (d.trans l)
    obtain ⟨r,d,u|u⟩ := (F j k).casesAt q
    · exact (diff r d).mp u r le_rfl ((eq r d).mp u)
    · exact u r le_rfl ((diff r d).mpr fun s k a =>
        u s k ((eq s (k.trans d)).mpr a))
  exact ⟨F,fun j i p e => le_antisymm (le_of_not_gt (sep _ _ _ e))
    (le_of_not_gt (sep i j p (fun k r d => (e k r d).symm)))⟩

theorem diagonal (h : ∀ j : Index μ, Nonempty (Hits P κ (Set.Iio j))) :
    SmallName.Internal.compare (ground P μ.ord) (bv_powerset (ground P κ.ord)) = ⊤ := by
  obtain ⟨F,sep⟩ := diagonal_codes h
  let A := Coordinates.ord P κ.ord
  let b (j) := A.write (F j)
  rw [slots,slots]
  apply compare_lower _ _ b (fun j => A.power (F j))
  intro j i p e
  apply sep j i p
  intro k r l
  have g := Value.down _ l e
  rw [← congrFun (A.trace_write (F j)) k,← congrFun (A.trace_write (F i)) k]
  exact ⟨mem_subst (eq_refl _ _) g,mem_subst (eq_refl _ _) (eq_flip g)⟩

theorem lower {i : ℕ} (l : i ≤ n) :
    SmallName.Internal.compare (ground (Forcing n) (height (i+1)).ord)
      (bv_powerset (ground (Forcing n) (height i).ord)) = ⊤ := by
  exact diagonal (fun j => hit l (Order.lt_succ_iff.mp (Index.small j)))

end Continuum.Preparation.Batch
end
