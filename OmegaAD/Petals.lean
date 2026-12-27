import OmegaAD.PairSelection

/-! Uniformly sized petals and an unbounded lower estimate for all their
heights. Empty petals are allowed. -/
noncomputable section
namespace OmegaAD.Selection
open Continuum Value Set Cardinal

abbrev Piece := Cohen Node ℕ

def petal (f : I → Piece) (r : Set Node) (i : I) := (f i).supp \ r

theorem thin (f : I → Piece) :
    ∃ (r : Set Node) (t : Set I), ℵ₀ < #t ∧ Delta.System (fun i => (f i).supp) r t ∧
      (∀ i ∈ t, ∀ j ∈ t, ∀ x ∈ r, (f i).val x = (f j).val x) ∧
      ∃ n, ∀ i ∈ t, Nonempty (Fin n ≃ petal f r i) := by
  classical
  obtain ⟨r,s,h,d⟩ := Delta.finite_system (fun i => (f i).supp)
    (aleph0_lt_aleph_one.trans_eq (mk_ord_toType _).symm) (fun i => (f i).fin)
  obtain ⟨i⟩ := mk_ne_zero_iff.mp (aleph0_pos.trans d).ne'
  let _ := ((f i.val).fin.subset (h.1 _ i.property)).to_subtype
  obtain ⟨t,k,m,e⟩ := Delta.thin le_rfl s d
    (fun j => fun x : r => (f j).val x.val) mk_le_aleph0
  let fin (j) : Fintype (petal f r j) := (show (petal f r j).Finite from (f j).fin.sdiff).fintype
  obtain ⟨u,l,b,w⟩ := Delta.thin le_rfl t m
    (fun j => @Fintype.card (petal f r j) (fin j)) mk_le_aleph0
  obtain ⟨j⟩ := mk_ne_zero_iff.mp (aleph0_pos.trans b).ne'
  have sub := l.trans k
  refine ⟨r,u,b,⟨fun _ a => h.1 _ (sub a),
    fun _ a _ c => h.2 _ (sub a) _ (sub c)⟩,
    fun _ a _ c x y => congrFun (e _ (l a) _ (l c)) ⟨x,y⟩,
    @Fintype.card _ (fin j.val),?_⟩
  intro i hi
  let _ := fin i
  exact ⟨(Fintype.equivFinOfCardEq (w i hi _ j.property)).symm⟩

theorem lower {t : Set I} (ht : ℵ₀ < #t)
    {n : ℕ} (v : t → Fin n → Node)
    (apart : ∀ i j, i ≠ j → ∀ x y, v i x ≠ v j y) :
    ∃ ρ : t → I, (∀ a, ∃ i, a < ρ i) ∧ ∀ i j, ρ i ≤ (v i j).1 := by
  let S (i : t) : Set I := insert i.val (range fun j => (v i j).1)
  choose ρ hit low using fun i => wellFounded_lt.has_min (S i) ⟨_,mem_insert ..⟩
  refine ⟨ρ,?_,fun i j => le_of_not_gt (low i _ (Or.inr ⟨j,rfl⟩))⟩
  intro a
  by_contra! small
  let Y := Iio (inc a)
  let _ : Countable Y := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp (Index.small _))
  let R (i : t) : Y ⊕ (Y × ℕ) → Prop
    | .inl j => i.val = j.val
    | .inr (j,k) => ∃ x, v i x = (j.val,k)
  have pick (i : t) : ∃ z, R i z := by
    let j : Y := ⟨ρ i,(Pattern.below_inc.mpr (small i))⟩
    rcases hit i with e|⟨x,e⟩
    · exact ⟨.inl j,e.symm⟩
    · exact ⟨.inr (j,(v i x).2),x,Prod.ext e rfl⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro i j eq
    have h := hf i
    rw [eq] at h
    have g := hf j
    generalize f j = z at h g
    cases z with
    | inl z => exact Subtype.ext (h.trans g.symm)
    | inr z =>
      obtain ⟨x,m⟩ := h
      obtain ⟨y,k⟩ := g
      exact Classical.byContradiction fun ne => apart i j ne x y (m.trans k.symm)
  exact ht.not_ge ((mk_le_of_injective inj).trans mk_le_aleph0)

end OmegaAD.Selection
