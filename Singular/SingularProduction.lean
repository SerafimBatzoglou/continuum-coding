import SingularPageRecovery
/-! The actual conditional tree-node values form one book in the full product.
The selector here can be any Boolean function of the two non-tree coordinates. -/
noncomputable section
namespace SingularProduct.Moving
open Continuum Cardinal Ordinal LevelTree
variable {κ : Cardinal.{0}} {S : Scale κ} {T : Table κ} {Q X : Type} [Preorder Q]
    {P : Type} [Preorder P] {p q : Total S T Q X}

theorem sameSign {v : Value P} {a b : Bool} {r : P}
    (f : (signed v a).atCond r) (g : (signed v b).atCond r) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (f _ le_rfl g).elim
  · exact (g _ le_rfl f).elim
  · rfl

theorem pageRow {i : Page κ} (h : i.actual S) :
    ∃ n x, S.page n x = i := by
  obtain ⟨a,inf,l,x⟩ := i
  obtain ⟨n,e,_⟩ := h
  change a = S.prev n at e
  subst a
  exact ⟨n,x,rfl⟩

abbrev Selector (κ : Cardinal.{0}) (Q X : Type) [Preorder Q] :=
  Index κ → Value (Q × Cohen X Bool)

def other (S : Scale κ) (T : Table κ) (Q X : Type) [Preorder Q] :
    Projection (Total S T Q X) (Q × Cohen X Bool) where
  proj p := p.2
  mono := fun _ _ h => h.2
  lift p y l := ⟨(p.1,y),⟨le_rfl,l⟩,le_rfl⟩

namespace Selector
variable (E : Selector κ Q X)
def flag (i : Page κ) (s : κ.IsSingular) (b : Bool) := signed (E (i.key s)) b

def raw (S : Scale κ) (T : Table κ) (i : Page κ) (k y : i.N) (p : Total S T Q X) :=
  ∃ n x, S.page n x = i ∧ ∃ b : Bool, (E.flag i S.singular b).atCond p.2 ∧
    ∃ a : (rows S T n (x,b)).Node, a.height.rank = k.rank ∧ a.val.rank = y.rank ∧
      (x,b) ∈ (p.1 n).supp ∧ (p.1 n).val (x,b) ≤ a

theorem rawDown {i : Page κ} {k y : i.N} (l : q ≤ p) (h : E.raw S T i k y p) :
    E.raw S T i k y q := by
  obtain ⟨n,x,e,b,f,a,r,u,m,t⟩ := h
  exact ⟨n,x,e,b,(E.flag i _ b).down l.2 f,a,r,u,(l.1 n).1 m,((l.1 n).2 _ m).trans t⟩

def produce (S : Scale κ) (T : Table κ) : Book κ (Total S T Q X) where
  bit z := BooleanTest.pull (other S T Q X) (E z)
  absent i := Value.close (fun _ => ¬ i.actual S)
  cell i k y := Value.close (E.raw S T i k y)

theorem flagAt {i : Page κ} {b : Bool} :
    ((E.produce S T).side S.singular i b).atCond p ↔ (E.flag i S.singular b).atCond p.2 := by
  cases b
  · constructor
    · intro h v l u
      exact h (p.1,v) ⟨le_rfl,l⟩ u
    · exact fun h _ l u => h _ l.2 u
  · rfl

theorem absentAt {i : Page κ} :
    ((E.produce S T).absent i).atCond p ↔ ¬i.actual S := by
  refine ⟨fun h => ?_,fun h q _ => ⟨q,le_rfl,h⟩⟩
  obtain ⟨_,_,d⟩ := h p le_rfl
  exact d

theorem live {i : Page κ} (u : (E.produce S T).live i p) : i.actual S := by
  obtain ⟨_,_,m⟩ := u
  obtain ⟨r,_,n,x,e,b,_,_,_,_,d,_⟩ := m _ le_rfl
  subst i
  exact (r.1 n).sub d

theorem atRaw {i : Page κ} {k y : i.N} (u : E.raw S T i k y p) :
    ((E.produce S T).cell i k y).atCond p :=
  fun q d => ⟨q,le_rfl,E.rawDown d u⟩

theorem reach (g : Sound T) {i : Page κ} (a : i.actual S) (k : i.N)
    (p : Total S T Q X) : ∃ q ≤ p, ∃ y, ((E.produce S T).cell i k y).atCond q := by
  obtain ⟨n,x,rfl⟩ := pageRow a
  obtain ⟨v,m,b,f⟩ := signDense (E ((S.page n x).key S.singular)) p.2
  have d : (x,b) ∈ selected S n := a
  obtain ⟨z,l,h,r⟩ := Product.dense (S.wide n).le (p.1 n) d
    ((g _ (S.inf n) (S.lt n)).normal _) k
  obtain ⟨w,e,u⟩ := Node.project (z.val (x,b)) r
  let q : Total S T Q X := (Function.update p.1 n z,v)
  have qp : q ≤ p := by
    refine ⟨?_,m⟩
    intro j
    by_cases t : j = n
    · subst j
      simpa [q] using l
    · simp [q,t]
  refine ⟨q,qp,w.val,E.atRaw ⟨n,x,rfl,b,f,w,congrArg _ e,rfl,?_⟩⟩
  simp only [q,Function.update_self]
  exact ⟨h,u⟩

end Selector
end SingularProduct.Moving
end
