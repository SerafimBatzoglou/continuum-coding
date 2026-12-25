module

public import Continuum.PathRequests
public import Continuum.RaiseTree

/-! # Choosing the last level of an end-extension limit

For closure, choose one path per short chain of old nodes. At a limit
of cofinality θ it is enough to cover each old node. This second form
permits exactly the paths tracked during the sealing argument.
-/

@[expose] public section
noncomputable section
namespace Continuum.Sealing.Approx
open Cardinal Set Stem

variable {ρ θ : Cardinal.{0}} {I : Type} (p : I → Approx θ ρ)

def Covers (Z : Set (Set (Index ρ))) :=
  ∀ q : Request θ (pool p), ∃ x ∈ Z, ∀ s ∈ q.nodes, Fits x s

theorem Covers.one {p : I → Approx θ ρ} {Z : Set (Set (Index ρ))}
    (cover : Covers p Z) (inf : ℵ₀ ≤ θ) {s} (m : s ∈ pool p) :
    ∃ x ∈ Z, Fits x s := by
  have size : #({s} : Set _) < θ := by rw [mk_singleton]; exact one_lt_aleph0.trans_le inf
  have ch : Chain {s} := by
    rintro a ha b hb _
    rw [mem_singleton_iff.mp ha,mem_singleton_iff.mp hb]
  obtain ⟨x,hx,h⟩ := cover ⟨_,singleton_subset_iff.mpr m,size,ch⟩
  exact ⟨x,hx,h s rfl⟩

theorem restrict_top {x y : Set (Index ρ)} {i j : Index ρ}
    (f : Fits y (cut x i)) (l : j < i) : j ∈ y ↔ j ∈ x := by
  have eq : y ∩ Iio i = x ∩ Iio i := f
  simpa [l] using Set.ext_iff.mp eq j

variable {h : Index ρ} {Z : Set (Set (Index ρ))}

theorem cap (reg : θ.IsRegular)
    (lub : IsLUB (range fun i => (p i).height) h)
    (paths : ∀ x ∈ Z, Path p x) (sz : #Z ≤ θ) (cover : Covers p Z) :
    ∃ a : Approx θ ρ, (∀ i, a ≤ p i) ∧ a.height = h ∧
      a.top = (fun x => x ∩ Iio h) '' Z := by
  let W := (fun x => x ∩ Iio h) '' Z
  have bound (i) : (p i).height ≤ h := lub.1 (mem_range_self i)
  have meet (q : Request θ (pool p)) : ∃ x ∈ W, ∀ s ∈ q.nodes, Fits x s := by
    obtain ⟨x,hx,fit⟩ := cover q
    refine ⟨_,mem_image_of_mem _ hx,?_⟩
    intro s hs
    obtain ⟨i,m⟩ := mem_iUnion.mp (q.sub hs)
    exact (fit s hs).lower (self (cut x h)) (m.1.trans (bound i))
  have one {s} (m : s ∈ pool p) : ∃ x ∈ W, Fits x s :=
    Covers.one (show Covers p W from meet) reg.aleph0_le m
  have trunc (x) (hx : x ∈ W) (i) : cut x (p i).height ∈ (p i).body := by
    obtain ⟨y,hy,rfl⟩ := hx
    have e : cut (y ∩ Iio h) (p i).height = cut y (p i).height :=
      Stem.ext rfl (by simp only [cut,inter_assoc,
        inter_eq_self_of_subset_right (Iio_subset_Iio (bound i))])
    rw [e]
    exact paths y hy i
  have nonempty : W.Nonempty := by
    have s : #(∅ : Set (Stem ρ)) < θ := by
      rw [mk_eq_zero _]
      exact aleph0_pos.trans_le reg.aleph0_le
    obtain ⟨x,hx,_⟩ := meet ⟨∅,empty_subset _,s,by simp [Chain]⟩
    exact ⟨x,hx⟩
  have split (x) (hx : x ∈ W) (j) (lt : j < h) :
      ∃ y ∈ W, Fits y (cut x j) ∧ (j ∈ y ↔ j ∉ x) := by
    obtain ⟨_,⟨i,rfl⟩,ji,_⟩ := lub.exists_between lt
    obtain ⟨_,t,ht,f⟩ := trunc x hx i
    obtain ⟨u,hu,fit,op⟩ := (p i).split t ht j ji
    obtain ⟨y,hy,g⟩ := one (s := cut u (p i).height)
      (mem_iUnion.mpr ⟨i,project hu le_rfl⟩)
    have fx := (fits_cut x j).lower f ji.le
    have fu := fx.lower fit le_rfl
    exact ⟨y,hy,fu.lower g ji.le,(restrict_top g ji).trans
      (op.trans (not_congr (restrict_top f ji)))⟩
  have closed (s : Set (Stem ρ)) (small : #s < θ) (ch : Chain s) (sub : ∀ t ∈ s, Below h W t) :
      ∃ x ∈ W, ∀ t ∈ s, Fits x t := by
    by_cases hit : ∃ t ∈ s, t.ht = h
    · obtain ⟨t,ht,e⟩ := hit
      obtain ⟨_,x,hx,fit⟩ := sub _ ht
      exact ⟨x,hx,fun a m => fit.down (ch _ m _ ht ((sub _ m).1.trans_eq e.symm))⟩
    have inc : s ⊆ pool p := by
      intro t m
      obtain ⟨l,x,hx,fit⟩ := sub _ m
      have lt := l.lt_of_ne fun e => hit ⟨t,m,e⟩
      obtain ⟨_,⟨i,rfl⟩,hi,_⟩ := lub.exists_between lt
      exact mem_iUnion.mpr ⟨i,downward (trunc _ hx i) (fit.above hi.le)⟩
    exact meet ⟨s,inc,small,ch⟩
  let a : Approx θ ρ := ⟨h,W,by rintro _ ⟨x,_,rfl⟩; exact inter_subset_right,
    mk_image_le.trans sz,nonempty,split,closed⟩
  refine ⟨a,?_,rfl,rfl⟩
  intro i
  apply le_of_top (bound i)
  · intro x hx
    exact one (mem_iUnion.mpr ⟨i,project hx le_rfl⟩)
  · intro x hx
    exact (trunc x hx i).2

theorem lower_at [Nonempty I] (reg : θ.IsRegular) (eq : Order.succ θ = ρ)
    (few : Delta.FewRoots θ (Stem ρ)) (dir : Directed (· ≥ ·) p) (sz : #I ≤ θ)
    (lub : IsLUB (range fun i => (p i).height) h) :
    ∃ a : Approx θ ρ, (∀ i, a ≤ p i) ∧ a.height = h := by
  choose x path through using continue_request p dir reg sz
  have small := Request.count few (pool_size p reg eq sz)
  have cov : Covers p (range x) := fun q => ⟨x q,mem_range_self _,through q⟩
  obtain ⟨a,l,e,_⟩ := cap p reg lub (by rintro _ ⟨q,rfl⟩; exact path q)
    (mk_range_le.trans small) cov
  exact ⟨a,l,e⟩

theorem lower [Nonempty I] (reg : θ.IsRegular) (eq : Order.succ θ = ρ)
    (few : Delta.FewRoots θ (Stem ρ)) (dir : Directed (· ≥ ·) p) (sz : #I < ρ) :
    ∃ a : Approx θ ρ, ∀ i, a ≤ p i := by
  have high : RegularHeight ρ := eq ▸
    (show RegularHeight (Order.succ θ) from
      ⟨isRegular_succ reg.aleph0_le,reg.aleph0_le.trans_lt (Order.lt_succ _)⟩)
  let heights := range fun i => (p i).height
  obtain ⟨b,hb⟩ := high.strict_bound sz (fun i => (p i).height)
  have bd : BddAbove heights := ⟨b,by rintro _ ⟨i,rfl⟩; exact (hb i).le⟩
  obtain ⟨m,hm,least⟩ := wellFounded_lt.has_min (upperBounds heights) bd
  obtain ⟨a,l,_⟩ := lower_at p reg eq few dir (Order.lt_succ_iff.mp (sz.trans_eq eq.symm))
    (h := m) ⟨hm,fun _ ht => le_of_not_gt (least _ ht)⟩
  exact ⟨a,l⟩

/-- At a θ-stage limit, node coverage implies short-chain coverage. -/
theorem covers_of_nodes {p : Index θ → Approx θ ρ} (reg : θ.IsRegular)
    (anti : Antitone p) (cover : ∀ s ∈ pool p, ∃ x ∈ Z, Fits x s) : Covers p Z := by
  intro q
  obtain ⟨k,hk⟩ := Delta.bounded_stage reg (fun i => (p i).body) q.small q.sub
  have sub : q.nodes ⊆ (p k).body := by
    intro s hs
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hk hs)
    exact keeps (anti i.property.le) hi
  obtain ⟨x,hx,f⟩ := (p k).closed q.nodes q.small q.chain fun _ h => sub h
  obtain ⟨y,hy,g⟩ := cover (cut x (p k).height) (mem_iUnion.mpr ⟨k,project hx le_rfl⟩)
  exact ⟨y,hy,fun s hs => (f s hs).lower g (sub hs).1⟩

end Continuum.Sealing.Approx
end
