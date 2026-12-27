import SingularFields
/-! Boolean record on the actual intermediate forcing. -/
noncomputable section
namespace Singular.Write
open Continuum Cardinal SingularProduct Read
variable {T : Trees} {n : ℕ} {p q : Visible T}

def value (T : Trees) (j : Fields) :=
  Classical.choose ((visibleValues _).mp (storedGen T j))
theorem valueAt (j : Fields) :
    (value T j).atCond p ↔ (stored T j).atCond p.out := by
  have eq : BooleanTest.pull (showPart T) (value T j) = stored T j :=
    Classical.choose_spec ((visibleValues _).mp (storedGen T j))
  rw [← eq]
  rfl

abbrev Table (T : Trees) := Bits → Value (Visible T)
def table (T : Trees) : Table T := fun x => ⨆ i : {j // address j = x}, value T i.val

theorem fieldAt (j : Fields) : table T (address j) = value T j := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨k,h⟩
    obtain rfl := address.injective h
    exact le_rfl
  exact le_iSup (fun i : {k // address k = address j} => value T i.val) ⟨j,rfl⟩

def side (A : Table T) (x : Bits) (b : Bool) :=
  if b then A (address (.inl x)) else (A (address (.inl x)))ᶜ
def node (A : Table T) {n : ℕ} (i : Places n) (k y : N n) :=
  A (address (.inr ⟨n,i,k,y⟩))

theorem sideAtTable (x : Bits) (b : Bool) :
    (side (table T) x b).atCond p ↔ bit T x b p.out := by
  have e : (value T (.inl x)).atCond p ↔ bit T x true p.out :=
    (valueAt _).trans (sideAt _ _ _ _)
  cases b with
  | true => simpa only [side,fieldAt,ite_true] using e
  | false =>
    simp only [side,fieldAt,Bool.false_eq_true,ite_false]
    constructor
    · intro h
      by_contra no
      obtain ⟨r,l,s⟩ := decideOther x false no
      exact h r l ((valueAt _).mpr ((sideAt _ _ _ _).mpr s))
    · intro h q l u
      have a := visibleBit x false l h
      have t := (sideAt _ _ _ _).mp ((valueAt _).mp u)
      exact Bool.false_ne_true (Option.some.inj (a.symm.trans t))

theorem pathAt (i : Labels n) (k y : N n) :
    (pathVal T i k y).atCond p.out ↔ Test T n i k y p.out := by
  unfold pathVal Test
  split
  · rename_i g
    exact ⟨fun t => ⟨g,t⟩,fun t => t.choose_spec⟩
  · rename_i g
    exact ⟨False.elim,fun t => g t.choose⟩

theorem nodeAt {i : Places n} {b : Bool} (k y : N n) (s : bit T i.val b p.out) :
    (node (table T) i k y).atCond p ↔ Test T n (i,b) k y p.out := by
  rw [node,fieldAt,valueAt,← pathAt,recoverNode]
  exact ⟨fun h => ⟨(sideAt _ _ _ _).mpr s,h⟩,fun h => h.2⟩

structure Law (A : Table T) (p : Visible T) : Prop where
  exact : ∀ x, ∀ q ≤ p, (A x).atCond q → ∃ j, address j = x
  total : ∀ n, ∀ i : Places n, ∀ k, ∀ q ≤ p, ∃ r ≤ q, ∃ y, (node A i k y).atCond r
  compatible : ∀ n, ∀ i : Places n, ∀ b k y l u, ∀ q ≤ p,
    (side A i.val b).atCond q → (node A i k y).atCond q → (node A i l u).atCond q →
      Fits (T n (i,b)) k y l u

theorem sideDense (A : Table T) (x : Bits) (q : Visible T) :
    ∃ r ≤ q, ∃ b, (side A x b).atCond r := by
  by_cases pos : ∃ r ≤ q, (side A x true).atCond r
  · obtain ⟨r,l,h⟩ := pos
    exact ⟨r,l,true,h⟩
  · exact ⟨q,le_rfl,false,fun r l h => pos ⟨r,l,h⟩⟩

theorem tableLaw (d : DecisionPattern T) (p : Visible T) : Law (table T) p := by
  constructor
  · intro x q _ h
    obtain ⟨_,_,j,_⟩ := (Value.some_at ..).mp h q le_rfl
    exact ⟨_,j.property⟩
  · intro n i k q _
    obtain ⟨r,l,b,s⟩ := sideDense (table T) i.val q
    have bitR := (sideAtTable _ _).mp s
    obtain ⟨D⟩ := (d n (i,b) r).1.mpr bitR
    obtain ⟨t,m,y,v⟩ := D.dense k r le_rfl
    exact ⟨t,m.trans l,y,(nodeAt k y (visibleBit _ _ m bitR)).mpr
      ((d n (i,b) r).2 D t m k y |>.mp (atWitness D v))⟩
  · intro n i b k y l u q _ s e f
    have bitQ := (sideAtTable _ _).mp s
    obtain ⟨D⟩ := (d n (i,b) q).1.mpr bitQ
    have a := ((d n (i,b) q).2 D q le_rfl k y).mpr ((nodeAt _ _ bitQ).mp e)
    have c := ((d n (i,b) q).2 D q le_rfl l u).mpr ((nodeAt _ _ bitQ).mp f)
    obtain ⟨_,_,h,g,co⟩ := pairWitness D a c ⟨q,le_rfl,le_rfl⟩
    refine ⟨D.level h,?_,fun lt => D.coherent lt h g co⟩
    rintro rfl
    exact D.unique h g co


variable {A : Table T} {i : Places n} {b : Bool}
def extract (h : Law A p) (l : q ≤ p) (s : (side A i.val b).atCond q) :
    BranchDecisions (T n (i,b)) q where
  D k y r := r ≤ q ∧ (node A i k y).atCond r
  dense k r m := by
    obtain ⟨t,u,y,v⟩ := h.total n i k r (m.trans l)
    exact ⟨t,u,y,u.trans m,v⟩
  level := by
    rintro k y r ⟨m,e⟩
    exact (h.compatible n i _ k y k y r (m.trans l) (Value.down _ m s) e e).1
  unique := by
    rintro k y u r t ⟨m,e⟩ ⟨_,f⟩ ⟨v,j,a⟩
    exact (h.compatible n i _ k y k u v (j.trans (m.trans l))
      (Value.down _ (j.trans m) s) (Value.down _ j e) (Value.down _ a f)).2.1 rfl
  coherent := by
    rintro k z y u r t lt ⟨m,e⟩ ⟨_,f⟩ ⟨v,j,a⟩
    exact (h.compatible n i _ k y z u v (j.trans (m.trans l))
      (Value.down _ (j.trans m) s) (Value.down _ j e) (Value.down _ a f)).2.2 lt

theorem sideForced (h : Law A p) (d : DecisionPattern T) (l : q ≤ p)
    (x : Bits) (b : Bool) (s : (side A x b).atCond q) : bit T x b q.out := by
  let i : Places (rowOf x) := ⟨x,rfl⟩
  exact (d _ (i,b) q).1.mp ⟨extract (i := i) h l s⟩

theorem nodeForced (h : Law A p) (d : DecisionPattern T) (l : q ≤ p)
    (s : (side A i.val b).atCond q) (k y : N n) :
    (node A i k y).atCond q ↔ (node (table T) i k y).atCond q := by
  let D := extract (i := i) h l s
  rw [nodeAt _ _ (sideForced h d l _ _ s),← (d _ (i,b) q).2 D q le_rfl k y]
  constructor
  · exact fun e => atWitness D ⟨le_rfl,e⟩
  · intro e
    apply Value.regular
    intro r m
    obtain ⟨t,u,_,a,v⟩ := e r m
    exact ⟨t,u,Value.down _ a v.2⟩

theorem fixed (h : Law A p) (d : DecisionPattern T) (l : q ≤ p) (j : Fields) :
    (A (address j)).atCond q ↔ (table T (address j)).atCond q := by
  rcases j with x|⟨n,i,k,y⟩
  · change (side A x true).atCond q ↔ (side (table T) x true).atCond q
    rw [sideAtTable]
    constructor
    · exact sideForced h d l x true
    · intro e
      apply Value.regular
      intro r m
      obtain ⟨t,u,b,s⟩ := sideDense A x r
      have a := sideForced h d (u.trans (m.trans l)) _ _ s
      obtain rfl := Option.some.inj (a.symm.trans (visibleBit _ _ (u.trans m) e))
      exact ⟨t,u,s⟩
  · change (node A i k y).atCond q ↔ (node (table T) i k y).atCond q
    constructor
    · intro e
      apply Value.regular
      intro r m
      obtain ⟨t,u,b,s⟩ := sideDense A i.val r
      have v := nodeForced (i := i) h d (u.trans (m.trans l)) s k y
      exact ⟨t,u,v.mp (Value.down _ (u.trans m) e)⟩
    · intro e
      apply Value.regular
      intro r m
      obtain ⟨t,u,b,s⟩ := sideDense A i.val r
      have v := nodeForced (i := i) h d (u.trans (m.trans l)) s k y
      exact ⟨t,u,v.mpr (Value.down _ (u.trans m) e)⟩

theorem unique (h : Law A p) (d : DecisionPattern T) (l : q ≤ p) (x : Bits) :
    (A x).atCond q ↔ (table T x).atCond q := by
  constructor
  · intro e
    obtain ⟨j,rfl⟩ := h.exact x q l e
    exact (fixed h d l j).mp e
  · intro e
    obtain ⟨j,rfl⟩ := (tableLaw d p).exact x q l e
    exact (fixed h d l j).mpr e

end Singular.Write
end
