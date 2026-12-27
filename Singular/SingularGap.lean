import SingularSurvival
/-! Protection at unselected heights. The first higher width may equal the
height of the tree being protected. Only proper initial segments of the
decision sequence need lower bounds. -/
noncomputable section
namespace SingularProduct.Gaps
open Continuum Set Cardinal
variable {θ ρ : Cardinal.{0}} {F : ℕ → Type} [∀ n, Preorder (F n)] {n : ℕ}
    {C R : Type} [Preorder C] [Preorder R]

theorem smallKnaster (inf : ℵ₀ ≤ θ) (eq : Order.succ θ = ρ) (sm : #C ≤ θ) :
    PairKnaster ρ C := by
  intro I f l
  have b : θ < #(univ : Set I) := by rw [mk_univ]; exact Order.succ_le_iff.mp (eq.le.trans l)
  obtain ⟨u,_,k,t⟩ := Delta.thin inf univ b f sm
  exact ⟨u,eq.ge.trans (Order.succ_le_iff.mpr k),
    fun i a j b => ⟨_,le_rfl,(t i a j b).le⟩⟩

theorem preserveCC (cl : ∀ j ≥ n, ShortClosed ρ (F j))
    (cc : ChainCondition ρ (C × Early F n × R)) {p : Full F × C}
    (B : AntichainDecisions ρ p R) : False := by
  have closed : ShortClosed ρ (Final F n) := by
    intro i x h
    choose v l using fun j : {j // n ≤ j} =>
      cl j.val j.property i (fun a => x a j) (fun _ _ k => h k j)
    exact ⟨v,fun a j => l j a⟩
  let E (z : Index ρ) (t : Final F n) :=
    ∃ q ≤ p, rest q.1 n = t ∧ ∃ y, B.D z y q
  have dense (z : Index ρ) (t : Final F n) (k : t ≤ rest p.1 n) :
      ∃ s ≤ t, E z s := by
    let q : Full F × C := (insertRest p.1 n t,p.2)
    have l : q ≤ p := by
      refine ⟨?_,le_rfl⟩
      intro j
      by_cases h : n ≤ j
      · simpa only [q,insertRest,rest,dite_eq_left h] using k ⟨j,h⟩
      · simp [q,insertRest,h]
    obtain ⟨s,h,y,d⟩ := B.dense z q l
    refine ⟨rest s.1 n,?_,s,h.trans l,rfl,y,d⟩
    intro j
    simpa only [q,rest,insertRest,dite_eq_left j.property] using h.1 j.val
  obtain ⟨t,dec,h⟩ := closed.sequence (rest p.1 n) E dense
  choose q _ back a d using fun z => (h z).2
  obtain ⟨x,y,ne,⟨b,w,v⟩,b1,b2⟩ := cc (fun z => ((q z).2,early (q z).1 n,a z))
  obtain ⟨m,mx,my⟩ := dec.directed_ge x y
  let r : Full F × C := (fun j => if l : n ≤ j then t m ⟨j,l⟩
    else w ⟨j,not_le.mp l⟩,b)
  have low (i : Index ρ) (g : t m ≤ t i)
      (k : (b,w,v) ≤ ((q i).2,early (q i).1 n,a i)) : r ≤ q i := by
    refine ⟨?_,k.1⟩
    intro j
    by_cases l : n ≤ j
    · rw [← back i] at g
      simpa only [r,dite_eq_left l,rest] using g ⟨j,l⟩
    · simpa only [r,dite_eq_right l,early] using k.2.1 ⟨j,not_le.mp l⟩
  exact B.conflict ne (d x) (d y) ⟨r,low x mx b1,low y my b2⟩ ⟨v,b1.2.2,b2.2.2⟩

theorem noBranch (inf : ℵ₀ ≤ θ) (eq : Order.succ θ = ρ)
    (size : ∀ j < n, #(F j) ≤ θ) (cl : ∀ j ≥ n, ShortClosed ρ (F j))
    (kn : PairKnaster ρ C) {L : LevelTree ρ} (split : L.Splitting)
    (cc : ChainCondition ρ L.Node) {p : Full F × C} (D : BranchDecisions L p) : False :=
  preserveCC cl (kn.product_cc (PairKnaster.product_cc (smallKnaster inf eq (earlySize inf size)) cc))
    (D.alternative_name split)

end SingularProduct.Gaps
end
