import Continuum.RaisedRecovery
import Continuum.TreeRelations

/-! # From the three bounded tree predicates to a branch name, and back -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)
open Preparation
open Preparation.Batch (width infinite height_le)
open Values (pointAt at_rank Reads reads_lex)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
open Iteration.Final BooleanTest
variable {i n : ℕ} {ρ : Cardinal.{0}}


open Set StationaryName
open Values (at_all at_ex guard_sup guard_inf)
variable {κ μ : Cardinal.{0}}

open Batch.Grove (Bits Proper Branch)

def predicates (L R : Continuum.Index κ → Continuum.Index κ → Value P) : Batch.Grove.Bits κ P
  | 0, x, y => (⨆ j, L x j) ⊓ Value.const P (Continuum.Index.rank y = 0)
  | 1, x, y => R x y
  | 2, x, y => L x y

def treeCheck (L R : Continuum.Index κ → Continuum.Index κ → Value P) :=
  (⨅ j, ⨆ x, L x j) ⊓
  ((⨅ x, ⨅ j, ⨅ k, L x j ⟹ (L x k ⟹ Value.const P (j = k))) ⊓
  ((⨅ x, ⨅ y, R x y ⟹ ⨆ j, ⨆ k, L x j ⊓ (L y k ⊓ Value.const P (j < k))) ⊓
  ((⨅ x, ⨅ y, ⨅ z, R x y ⟹ (R y z ⟹ R x z)) ⊓
  ((⨅ j, ⨅ k, ⨅ y, Value.const P (j < k) ⟹ (L y k ⟹ ⨆ x, L x j ⊓ R x y)) ⊓
   (⨅ x, ⨅ y, ⨅ z, R x z ⟹ (R y z ⟹ (R x y ⊔ (Value.const P (x = y) ⊔ R y x))))))))

variable {L R : Continuum.Index κ → Continuum.Index κ → Value P}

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
    have ne (u v : Continuum.Index κ) (hu : (L u j).atCond q) (hv : (L v j).atCond q)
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
theorem recovered {Z : Batch.Grove.Bits κ P} (u : Proper Z p) :
    Proper (predicates (Z 2) (Z 1)) p :=
  ⟨fun _ _ _ _ => and_comm,u.onto,u.disjoint,u.typed,u.trans,u.previous,u.unique,u.linear⟩

omit [Nonempty P] in
theorem recovered_read {Z : Batch.Grove.Bits κ P} (u : Proper Z p)
    (k : Fin 3) (x y : Continuum.Index κ) (r : Bool → Value P) (h : (reads (Z k x y) r).atCond p) :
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

def meetsTree (L R : Continuum.Index κ → Continuum.Index κ → Value P) (S : Continuum.Index κ → Value P) :=
  (⨅ j, ⨆ x, S x ⊓ L x j) ⊓
    ⨅ j, ⨅ k, ⨅ x, ⨅ y, Value.const P (j < k) ⟹
      (S x ⟹ (L x j ⟹ (S y ⟹ (L y k ⟹ R x y))))

omit [Nonempty P] in
theorem through_of_meets (reg : RegularHeight κ) (u : Proper (predicates L R) p)
    {S : Continuum.Index κ → Value P} (s : (meetsTree L R S).atCond p) :
    Nonempty (Branch (predicates L R) p) := by
  have := reg.no_max
  simp only [meetsTree,inf_at,all_at,imp,imp_at] at s
  let D (j x : Continuum.Index κ) (q : P) := q ≤ p ∧ (S x).atCond q ∧ (L x j).atCond q
  have step {j k x y : Continuum.Index κ} {q r} (lt : j < k) (a : D j x q) (b : D k y r) :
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
theorem meets_of_through {Z : Batch.Grove.Bits κ P} (u : Proper Z p) (h : Nonempty (Branch Z p)) :
    ∃ S, (meetsTree (Z 2) (Z 1) S).atCond p := by
  obtain ⟨b⟩ := h
  let S (x : Continuum.Index κ) := Value.close fun q => ∃ j r, q ≤ r ∧ b.D j x r
  refine ⟨S,(all_at ..).mpr fun j => (some_at ..).mpr ?_,?_⟩
  · intro q l
    obtain ⟨r,k,x,e⟩ := b.dense j q l
    exact ⟨r,k,x,fun v d => ⟨v,le_rfl,j,r,d,e⟩,b.level e⟩
  simp only [all_at,imp,imp_at]
  intro j k x y q a lt r d sx s c lx t g sy v e ly
  apply Value.regular
  intro o i
  obtain ⟨w,z,m,r',wr,f⟩ := sx o (i.trans (e.trans (g.trans c)))
  obtain ⟨n,l,b',t',nt,h⟩ := sy w (z.trans (i.trans e))
  have nw := l.trans (z.trans i)
  have np := nw.trans (e.trans (g.trans (c.trans (d.trans a))))
  obtain rfl := u.disjoint n np m j x (Value.down _ (l.trans wr) (b.level f))
    (Value.down _ (nw.trans (e.trans g)) lx)
  obtain rfl := u.disjoint n np b' k y (Value.down _ nt (b.level h)) (Value.down _ nw ly)
  exact ⟨n,l.trans z,b.coherent lt f h n (l.trans wr) nt⟩

end Continuum.FiniteHeight.Raised
end
