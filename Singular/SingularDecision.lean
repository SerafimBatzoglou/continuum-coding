import SingularVisible
/-! No internality assumption on the branch decisions in Visible. -/
namespace SingularProduct
open Continuum Set Cardinal
variable {T : Trees} {p : Visible T} {ρ : Cardinal.{0}} {L : LevelTree ρ}

def witness (D : BranchDecisions L p) (j x : Index ρ) : Value (Visible T) :=
  Value.close (fun a => ∃ s, a ≤ s ∧ D.D j x s)

theorem atWitness (D : BranchDecisions L p) {j x : Index ρ} {a : Visible T}
    (d : D.D j x a) : (witness D j x).atCond a :=
  fun q l => ⟨q,le_rfl,a,l,d⟩

theorem pairWitness (D : BranchDecisions L p) {j k x y : Index ρ} {a b : Visible T}
    (e : (witness D j x).atCond a) (f : (witness D k y).atCond b)
    (c : Compatible a b) : ∃ s t, D.D j x s ∧ D.D k y t ∧ Compatible s t := by
  obtain ⟨r,l,m⟩ := c
  obtain ⟨u,w,s,i,d⟩ := e r l
  obtain ⟨v,z,t,h,g⟩ := f u (w.trans m)
  exact ⟨s,t,d,g,v,z.trans i,h⟩

def readUp (D : BranchDecisions L p) : BranchDecisions L p.out where
  D j x q := (witness D j x).atCond ⟨q⟩
  dense j q l := by
    let π := showPart T
    obtain ⟨s,m,x,d⟩ := D.dense j (π.proj q) (π.mono l)
    obtain ⟨t,u,z⟩ := π.lift q s m
    exact ⟨t,u,x,(witness D j x).down z (atWitness D d)⟩
  level := by
    intro j x q h
    obtain ⟨_,_,_,_,d⟩ := h _ le_rfl
    exact D.level d
  unique := by
    rintro j x y a b e f ⟨r,l,m⟩
    obtain ⟨_,_,d,g,c⟩ := pairWitness D e f
      ⟨_,(showPart T).mono l,(showPart T).mono m⟩
    exact D.unique d g c
  coherent := by
    rintro j k x y a b lt e f ⟨r,l,m⟩
    obtain ⟨_,_,d,g,c⟩ := pairWitness D e f
      ⟨_,(showPart T).mono l,(showPart T).mono m⟩
    exact D.coherent lt d g c

theorem readInternal (D : BranchDecisions L p) : Internal (readUp D) :=
  fun j x => ⟨_,(visibleValues _).mpr ⟨witness D j x,rfl⟩,fun _ => Iff.rfl⟩

theorem readDown {A : BranchDecisions L p.out} (h : Internal A) :
    ∃ D : BranchDecisions L p, ∀ j x a, a ≤ p.out → A.D j x a → D.D j x ⟨a⟩ := by
  let π := showPart T
  have inv (j x) : Respects π (fun _ => True) (A.D j x) := by
    obtain ⟨v,g,e⟩ := h j x
    intro q r _ _ l d
    exact (e _).mpr (l _ g ((e _).mp d))
  exact ⟨descendBranch π (fun _ => True) (fun _ _ _ _ => trivial) trivial A inv,
    fun _ _ a l d => ⟨a,l,rfl,d⟩⟩

variable {n : ℕ} {i : Labels n}
theorem decisions (h : Arithmetic) (g : Forest T) (norm : (T n i).Normal)
    {b : Bool} (side : bit T i.1.val b p.out) :
    (Nonempty (BranchDecisions (T n i) p) ↔ i.2 = b) ∧
    ∀ D : BranchDecisions (T n i) p, ∀ q ≤ p, ∀ j x,
      (witness D j x).atCond q ↔ Test T n i j x q.out := by
  constructor
  · constructor
    · rintro ⟨D⟩
      exact chosenOnly h g (readUp D) (readInternal D) b side
    · intro eq
      obtain ⟨A,z⟩ := (exactSide h g norm b side).mpr eq
      obtain ⟨D,_⟩ := readDown (p := p) z
      exact ⟨D⟩
  intro D q l j x
  have eq := chosenOnly h g (readUp D) (readInternal D) b side
  subst b
  obtain ⟨w,m,ew⟩ := internalPositive norm side j x
  obtain ⟨z,ez⟩ := (visibleValues w).mp m
  have loc (s : Visible T) (a : s ≤ q) :
      ∃ t ≤ s, (witness D j x).atCond t ↔ z.atCond t := by
    obtain ⟨t,k,d⟩ := (showPart T).lift p.out s (a.trans l)
    refine ⟨_,d,?_⟩
    have e : z.atCond ((showPart T).proj t) ↔ w.atCond t := by rw [← ez]; rfl
    exact (exactNode h g norm side (readUp D) (readInternal D) t k j x).trans
      ((ew t).trans e.symm)
  have same : (witness D j x).atCond q ↔ z.atCond q := by
    constructor
    · intro hp
      apply z.regular
      intro s a
      obtain ⟨t,d,e⟩ := loc s a
      exact ⟨t,d,e.mp ((witness D j x).down (d.trans a) hp)⟩
    · intro hp
      apply (witness D j x).regular
      intro s a
      obtain ⟨t,d,e⟩ := loc s a
      exact ⟨t,d,e.mpr (z.down (d.trans a) hp)⟩
  exact same.trans ((show z.atCond q ↔ w.atCond q.out from by rw [← ez]; rfl).trans
    (ew q.out).symm)
end SingularProduct
