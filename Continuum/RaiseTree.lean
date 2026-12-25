module

public import Continuum.BinaryTree

/-! # Raising an approximation through any interval of heights -/

@[expose] public section
noncomputable section
namespace Continuum.Sealing.Approx
open Cardinal Set Stem

variable {ρ θ : Cardinal.{0}} (a : Approx θ ρ) (h : Index ρ)

/-- Above the old top allow every binary continuation with fewer than
θ ones. This works even across limits of cofinality θ. -/
def raised : Set (Set (Index ρ)) :=
  {x | x ⊆ Iio h ∧ x ∩ Iio a.height ∈ a.top ∧ #(x \ Iio a.height : Set _) < θ}

theorem count (reg : θ.IsRegular) (eq : Order.succ θ = ρ)
    (few : Delta.FewRoots θ (Index ρ)) : #(a.raised h) ≤ θ := by
  let f : ↥(a.raised h) → ↥a.top × Delta.Roots θ (Iio h) := fun x =>
    (⟨_,x.property.2.1⟩,⟨_,sdiff_subset.trans x.property.1,x.property.2.2⟩)
  have inj : Function.Injective f := by
    intro x y e
    have old : x.val ∩ Iio a.height = y.val ∩ Iio a.height :=
      congrArg (fun z => z.1.val) e
    have tail : x.val \ Iio a.height = y.val \ Iio a.height :=
      congrArg (fun z => z.2.val) e
    apply Subtype.ext
    ext j
    have ho := Set.ext_iff.mp old j
    have ht := Set.ext_iff.mp tail j
    simp only [mem_inter_iff,mem_sdiff] at ho ht
    tauto
  apply (mk_le_of_injective inj).trans
  rw [mk_prod,lift_id,lift_id]
  exact (mul_le_mul' a.size (few _ (Order.lt_succ_iff.mp
    ((Index.small h).trans_eq eq.symm)))).trans_eq (mul_eq_self reg.aleph0_le)

variable {a h} {x : Set (Index ρ)}

theorem old (lt : 0 < θ) (l : a.height ≤ h) (hx : x ∈ a.top) : x ∈ a.raised h := by
  have sub := a.bounded _ hx
  refine ⟨sub.trans (Iio_subset_Iio l),by rwa [inter_eq_self_of_subset_left sub],?_⟩
  rw [sdiff_eq_empty.mpr sub,mk_eq_zero _]
  exact lt

theorem back (hx : x ∈ a.raised h) : ∃ y ∈ a.top, Fits y (cut x a.height) :=
  ⟨_,hx.2.1,self (cut x a.height)⟩

theorem split_raised (reg : θ.IsRegular) (l : a.height ≤ h)
    (hx : x ∈ a.raised h) (i : Index ρ) (lt : i < h) :
    ∃ y ∈ a.raised h, Fits y (cut x i) ∧ (i ∈ y ↔ i ∉ x) := by
  have pos := aleph0_pos.trans_le reg.aleph0_le
  rcases lt_or_ge i a.height with hi|hi
  · obtain ⟨z,hz,e⟩ := back hx
    obtain ⟨y,hy,g,flip⟩ := a.split _ hz _ hi
    have low := (fits_cut x i).lower e hi.le
    have ii : i ∈ z ↔ i ∈ x := by
      have eq : z ∩ Iio a.height = x ∩ Iio a.height := e
      simpa [hi] using Set.ext_iff.mp eq i
    exact ⟨y,old pos l hy,low.lower g le_rfl,flip.trans (not_congr ii)⟩
  · let b := x ∩ Iio i
    have m : b ∈ a.raised h := by
      refine ⟨inter_subset_left.trans hx.1,?_,?_⟩
      · simpa only [b,inter_assoc,inter_eq_self_of_subset_right (Iio_subset_Iio hi)] using hx.2.1
      · exact (mk_le_mk_of_subset (sdiff_subset_sdiff_left inter_subset_left)).trans_lt hx.2.2
    by_cases ix : i ∈ x
    · exact ⟨b,m,self (cut x i),by simp [b,ix]⟩
    have top : insert i b ∈ a.raised h := by
      refine ⟨insert_subset_iff.mpr ⟨lt,m.1⟩,?_,?_⟩
      · have eq : insert i b ∩ Iio a.height = b ∩ Iio a.height := by
          ext j
          simp only [mem_inter_iff,mem_insert_iff,mem_Iio]
          grind
        rw [eq]
        exact m.2.1
      · have sub : insert i b \ Iio a.height ⊆ {i} ∪ (b \ Iio a.height) := by grind
        exact (mk_le_mk_of_subset sub).trans_lt ((mk_union_le _ _).trans_lt
          (add_lt_of_lt reg.aleph0_le (by rw [mk_singleton]; exact one_lt_aleph0.trans_le reg.aleph0_le) m.2.2))
    refine ⟨_,top,?_,by simp [ix]⟩
    change insert i b ∩ Iio i = b
    ext j
    simp [b]
    grind

theorem closed_raised (reg : θ.IsRegular) (l : a.height ≤ h)
    (s : Set (Stem ρ)) (sz : #s < θ) (chain : Chain s)
    (sub : ∀ v ∈ s, Below h (a.raised h) v) :
    ∃ x ∈ a.raised h, ∀ v ∈ s, Fits x v := by
  by_cases lo : ∀ v ∈ s, v.ht ≤ a.height
  · have prev : ∀ v ∈ s, Below a.height a.top v := by
      intro v hv
      obtain ⟨_,y,hy,f⟩ := sub v hv
      obtain ⟨z,hz,e⟩ := back hy
      exact ⟨lo v hv,z,hz,f.lower e (lo _ hv)⟩
    obtain ⟨y,hy,f⟩ := a.closed s sz chain prev
    exact ⟨y,old (aleph0_pos.trans_le reg.aleph0_le) l hy,f⟩
  push Not at lo
  obtain ⟨v,hv,hi⟩ := lo
  refine ⟨unionPath s,⟨?_,?_,?_⟩,fun _ m => chain.through m⟩
  · exact iUnion_subset fun t => t.val.bd.trans (Iio_subset_Iio (sub _ t.property).1)
  · obtain ⟨_,y,hy,f⟩ := sub v hv
    have eq : unionPath s ∩ Iio a.height = y ∩ Iio a.height := by
      have e := chain.through hv
      exact (fits_cut y a.height).lower (j := v.ht)
        ((show unionPath s ∩ Iio v.ht = v.bits from e).trans f.symm) hi.le
    rw [eq]
    exact hy.2.1
  · have few (t : s) : #(t.val.bits \ Iio a.height : Set _) < θ := by
      obtain ⟨_,y,hy,f⟩ := sub _ t.property
      exact (mk_le_mk_of_subset (sdiff_subset_sdiff_left f.sub)).trans_lt hy.2.2
    rw [unionPath,iUnion_sdiff]
    exact (card_iUnion_lt_iff_forall_of_isRegular reg sz).mpr few

theorem raise (reg : θ.IsRegular) (eq : Order.succ θ = ρ)
    (few : Delta.FewRoots θ (Index ρ)) (l : a.height ≤ h) :
    ∃ b ≤ a, b.height = h := by
  have incl := fun x => old (a := a) (aleph0_pos.trans_le reg.aleph0_le) l (x := x)
  let b : Approx θ ρ := ⟨h,a.raised h,fun _ hx => hx.1,a.count h reg eq few,
    a.inhabited.mono (fun _ => incl _),fun _ => split_raised reg l,closed_raised reg l⟩
  exact ⟨b,le_of_top l (fun x hx => ⟨x,incl _ hx,rfl⟩) (fun _ => back),rfl⟩

end Continuum.Sealing.Approx
end
