import Continuum.TableSlots

/-! # Recovering the full tree predicates from the two binary relations -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
open Iteration.Final BooleanTest
open Tower.Eval (Bits Proper Through Requests)
variable {i n : ℕ}

def predicates (L R : Points i → Points i → Value P) : Tower.Eval.Bits i P
  | 0, x, y => (⨆ j, L x j) ⊓ Value.const P (Continuum.Index.rank y = 0)
  | 1, x, y => R x y
  | 2, x, y => L x y

def treeCheck (L R : Points i → Points i → Value P) :=
  (⨅ j, ⨆ x, L x j) ⊓
  ((⨅ x, ⨅ j, ⨅ k, L x j ⟹ (L x k ⟹ Value.const P (j = k))) ⊓
  ((⨅ x, ⨅ y, R x y ⟹ ⨆ j, ⨆ k, L x j ⊓ (L y k ⊓ Value.const P (j < k))) ⊓
  ((⨅ x, ⨅ y, ⨅ z, R x y ⟹ (R y z ⟹ R x z)) ⊓
  ((⨅ j, ⨅ k, ⨅ y, Value.const P (j < k) ⟹ (L y k ⟹ ⨆ x, L x j ⊓ R x y)) ⊓
   (⨅ x, ⨅ y, ⨅ z, R x z ⟹ (R y z ⟹ (R x y ⊔ (Value.const P (x = y) ⊔ R y x))))))))

variable {L R : Points i → Points i → Value P}

omit [Nonempty P] in
theorem check_iff : (treeCheck L R).atCond p ↔ Proper (predicates L R) p := by
  simp only [treeCheck,inf_at,all_at,imp,imp_at]
  constructor
  · rintro ⟨o,d,t,r,a,c⟩
    have disj : ∀ q ≤ p, ∀ j k x, (L x j).atCond q → (L x k).atCond q → j = k :=
      fun q l j k x h => d x j k q l h q le_rfl
    have typed : ∀ q ≤ p, ∀ x y, (R x y).atCond q → ∀ r ≤ q,
        ∃ s ≤ r, ∃ j k, (L x j).atCond s ∧ (L y k).atCond s ∧ j < k := by
      intro q l x y u r k
      obtain ⟨s,b,j,m⟩ := (some_at ..).mp (t x y q l u) r k
      obtain ⟨v,g,w,h,e,lt⟩ := (some_at ..).mp m s le_rfl
      exact ⟨v,g.trans b,j,w,h,e,lt⟩
    have lin : ∀ q ≤ p, ∀ x y z, (R x z).atCond q → (R y z).atCond q →
        x = y ∨ (R x y ⊔ R y x).atCond q := by
      intro q l x y z h g
      by_cases ne : x = y
      · exact Or.inl ne
      right
      intro s k
      obtain ⟨v,b,e|e⟩ := c x y z q l h q le_rfl g s k
      · exact ⟨v,b,.inl e⟩
      obtain ⟨w,t,u⟩ := e v le_rfl
      exact ⟨w,t.trans b,.inr (u.resolve_left ne)⟩
    refine ⟨fun _ _ _ _ => and_comm,o,disj,typed,
      fun q l x y z h => r x y z q l h q le_rfl,
      fun q l j k y lt => a j k y q l lt q le_rfl,?_,lin⟩
    intro q l j x y z hx bx hy by'
    have ne (u v : Points i) (hu : (L u j).atCond q) (hv : (L v j).atCond q)
        (s : P) (k : s ≤ q) (g : (R u v).atCond s) : False := by
      obtain ⟨a,d,i,b,m,n,t⟩ := typed s (k.trans l) u v g s le_rfl
      have h := d.trans k
      exact t.ne ((disj a (h.trans l) i j u m (Value.down _ h hu)).trans
        (disj a (h.trans l) j b v (Value.down _ h hv) n))
    rcases lin q l x y z bx by' with e|e
    · exact e
    obtain ⟨s,k,u|u⟩ := e q le_rfl
    · exact False.elim (ne x y hx hy s k u)
    · exact False.elim (ne y x hy hx s k u)
  · intro u
    refine ⟨u.onto,fun x j k q l h r d => u.disjoint r (d.trans l) j k x (Value.down _ d h),
      ?_,fun x y z q l h r d => u.trans r (d.trans l) x y z (Value.down _ d h),
      fun j k y q l lt r d => u.previous r (d.trans l) j k y lt,?_⟩
    · intro x y q l h
      apply (some_at ..).mpr
      intro r k
      obtain ⟨s,d,j,w,g,b,t⟩ := u.typed q l x y h r k
      exact ⟨s,d,j,pick_at w ⟨g,b,t⟩⟩
    · intro x y z q l h r d g
      rcases u.linear r (d.trans l) x y z (Value.down _ d h) g with e|e
      · exact right_at (left_at e)
      intro s k
      obtain ⟨a,b,w|w⟩ := e s k
      · exact ⟨a,b,.inl w⟩
      · exact ⟨a,b,.inr (right_at w)⟩

omit [Nonempty P] in
theorem recovered {Z : Tower.Eval.Bits i P} (u : Proper Z p) :
    Proper (predicates (Z 2) (Z 1)) p :=
  ⟨fun _ _ _ _ => and_comm,u.onto,u.disjoint,u.typed,u.trans,u.previous,u.unique,u.linear⟩

omit [Nonempty P] in
theorem recovered_read {Z : Tower.Eval.Bits i P} (u : Proper Z p)
    (k : Fin 3) (x y : Points i) (r : Bool → Value P) (h : (reads (Z k x y) r).atCond p) :
    (reads (predicates (Z 2) (Z 1) k x y) r).atCond p := by
  have e : Same p (Z k x y) (predicates (Z 2) (Z 1) k x y) := by
    intro q l
    fin_cases k
    · exact (u.unary q l x y).trans and_comm
    · rfl
    · rfl
  rw [reads,some_at] at h ⊢
  intro q l
  obtain ⟨s,a,b,d,g⟩ := h q l
  refine ⟨s,a,b,?_,g⟩
  cases b
  · exact fun v t m => d v t ((e v (t.trans (a.trans l))).mpr m)
  · exact (e s (a.trans l)).mp d

def meetsTree (L R : Points i → Points i → Value P) (S : Points i → Value P) :=
  (⨅ j, ⨆ x, S x ⊓ L x j) ⊓
    ⨅ j, ⨅ k, ⨅ x, ⨅ y, Value.const P (j < k) ⟹
      (S x ⟹ (L x j ⟹ (S y ⟹ (L y k ⟹ R x y))))

omit [Nonempty P] in
theorem through_of_meets (reg : RegularHeight (base i)) (u : Proper (predicates L R) p)
    {S : Points i → Value P} (s : (meetsTree L R S).atCond p) :
    Nonempty (Through (predicates L R) p) := by
  have := reg.no_max
  simp only [meetsTree,inf_at,all_at,imp,imp_at] at s
  let D (j x : Points i) (q : P) := q ≤ p ∧ (S x).atCond q ∧ (L x j).atCond q
  have step {j k x y : Points i} {q r} (lt : j < k) (a : D j x q) (b : D k y r) :
      ∀ t ≤ q, t ≤ r → (R x y).atCond t := by
    intro t l m
    exact s.2 j k x y q a.1 lt q le_rfl a.2.1 q le_rfl a.2.2
      t l (Value.down _ m b.2.1) t le_rfl (Value.down _ m b.2.2)
  refine ⟨⟨D,fun h => h.1,?_,fun h => h.2.2,?_,fun l a b => step l a b⟩⟩
  · intro j q l
    obtain ⟨r,k,x,a,b⟩ := (some_at ..).mp (s.1 j) q l
    exact ⟨r,k,x,k.trans l,a,b⟩
  · rintro j x y q r a b ⟨t,l,k⟩
    obtain ⟨m,lt⟩ := exists_gt j
    obtain ⟨w,d,z,h,g⟩ := (some_at ..).mp (s.1 m) t (l.trans a.1)
    have c : D m z w := ⟨d.trans (l.trans a.1),h,g⟩
    exact u.unique w c.1 j x y z (Value.down _ (d.trans l) a.2.2) (step lt a c w (d.trans l) le_rfl)
      (Value.down _ (d.trans k) b.2.2) (step lt b c w (d.trans k) le_rfl)

omit [Nonempty P] in
theorem meets_of_through {Z : Tower.Eval.Bits i P} (u : Proper Z p) (h : Nonempty (Through Z p)) :
    ∃ S, (meetsTree (Z 2) (Z 1) S).atCond p := by
  obtain ⟨f,g⟩ := (Tower.Full.branch_iff Z).mpr h
  simp only [Tower.Full.branch,meetsTree,inf_at,all_at,imp,imp_at,and_imp] at g ⊢
  obtain ⟨hit,lev,_,step⟩ := g
  let S (x) := ⨆ j, f j x
  have select (x j) (q) (d : q ≤ p) (a : (S x).atCond q) (b : (Z 2 x j).atCond q) :
      (f j x).atCond q := by
    apply Value.regular
    intro r k
    obtain ⟨s,t,w,c⟩ := (some_at ..).mp a r k
    have sp := t.trans (k.trans d)
    have eq := u.disjoint s sp w j x (lev w x s sp c) (Value.down _ (t.trans k) b)
    exact ⟨s,t,eq ▸ c⟩
  refine ⟨S,?_,?_⟩
  · intro j
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,k,x,a⟩ := (some_at ..).mp (hit j) q l
    exact ⟨r,k,x,pick_at j a,lev j x r (k.trans l) a⟩
  · intro j k x y q a lt r b sx s c lx t d sy v e ly
    have sp := c.trans (b.trans a)
    have vp := e.trans (d.trans sp)
    exact step j k lt x y v vp (Value.down _ (e.trans d) (select x j s sp (Value.down _ c sx) lx))
      (select y k v vp (Value.down _ e sy) ly)

end Continuum.FiniteHeight.Values
end
