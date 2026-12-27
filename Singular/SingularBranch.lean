import SingularAlgebra
namespace SingularProduct
open Continuum Set LevelTree
variable {T : Trees} {n : ℕ} {i : Labels n} {p : All T}

theorem extendsChosen {a : (T n i).Node} {p q : All T} (l : q ≤ p)
    (h : chosen T n i a p) : chosen T n i a q :=
  ⟨bitDown _ _ p q l h.1,(l.1 n).1 h.2.1,((l.1 n).2 _ h.2.1).trans h.2.2⟩

def Test (T : Trees) (n : ℕ) (i : Labels n) (k x : Index (ht n)) (p : All T) :=
  ∃ h : x ∈ (T n i).level k, (Value.close (chosen T n i ⟨x,k,h⟩)).atCond p

theorem consistent {j k x y} {q : All T} (a : Test T n i j x p) (b : Test T n i k y q)
    (co : Compatible p q) {hx : x ∈ (T n i).level j} {hy : y ∈ (T n i).level k} :
    Compatible (⟨x,j,hx⟩ : (T n i).Node) ⟨y,k,hy⟩ := by
  obtain ⟨r,l,m⟩ := co
  obtain ⟨_,f⟩ := a
  obtain ⟨_,g⟩ := b
  obtain ⟨s,d,u⟩ := f r l
  obtain ⟨t,e,v⟩ := g s (d.trans m)
  exact ⟨_,(extendsChosen e u).2.2,v.2.2⟩

theorem reachesNode (norm : (T n i).Normal) (k : Index (ht n))
    (side : bit T i.1.val i.2 p) :
    ∃ q ≤ p, ∃ a : (T n i).Node, a.height = k ∧ chosen T n i a q := by
  obtain ⟨z,l,h,m⟩ := Product.dense (widthInf n).le (p.1 n) (mem_univ i) norm k
  obtain ⟨a,e,d⟩ := Node.project (z.val i) m
  let q : All T := (Function.update p.1 n z,p.2)
  have qp : q ≤ p := by
    refine ⟨?_,le_rfl⟩
    intro j
    by_cases t : j = n
    · subst j
      simpa [q] using l
    · simp [q,t]
  refine ⟨q,qp,a,e,side,?_⟩
  simp only [q,Function.update_self]
  exact ⟨h,d⟩

def positive (norm : (T n i).Normal) (side : bit T i.1.val i.2 p) :
    BranchDecisions (T n i) p where
  D := Test T n i
  dense := by
    intro k q l
    obtain ⟨r,d,a,e,m⟩ := reachesNode norm k (bitDown _ _ p q l side)
    subst k
    exact ⟨r,d,a.val,a.mem,fun s u => ⟨s,le_rfl,extendsChosen u m⟩⟩
  level h := h.choose
  unique a b co := congrArg Node.val (Node.same (consistent a b co
    (hx := a.choose) (hy := b.choose)) rfl)
  coherent lt a b co := Node.pred_of_lt (consistent a b co
    (hx := a.choose) (hy := b.choose)) lt

theorem internalPositive (norm : (T n i).Normal) (side : bit T i.1.val i.2 p) :
    Internal (positive norm side) := by
  intro k x
  by_cases h : x ∈ (T n i).level k
  · exact ⟨_,Generated.node n i ⟨x,k,h⟩,fun _ => ⟨fun a => a.choose_spec,fun a => ⟨h,a⟩⟩⟩
  · have bot : Generated T ⊥ := by
      rw [← sSup_empty]
      exact Generated.join (by simp)
    exact ⟨_,bot,fun _ => ⟨fun a => (h a.choose).elim,fun a => False.elim a⟩⟩

theorem agrees (h : Arithmetic) (g : Forest T) (D : BranchDecisions (T n i) p)
    (q : All T) (l : q ≤ p) (a b : (T n i).Node)
    (eq : a.height = b.height) (yes : chosen T n i a q) (d : D.D b.height b.val q) : a = b := by
  let D' : BranchDecisions (T n i) q :=
    ⟨D.D,fun j r k => D.dense j r (k.trans l),D.level,D.unique,D.coherent⟩
  obtain ⟨w,u,v⟩ := (checked T (fun _ => univ) h g Bits).2 n i q D' |>.2 b d yes.2.1
  exact Node.same ⟨w,u.trans yes.2.2,v⟩ eq

theorem exactSide (h : Arithmetic) (g : Forest T) (norm : (T n i).Normal)
    (b : Bool) (side : bit T i.1.val b p) :
    (∃ D : BranchDecisions (T n i) p, Internal D) ↔ i.2 = b := by
  constructor
  · rintro ⟨D,m⟩
    exact chosenOnly h g D m b side
  · intro eq
    subst b
    exact ⟨positive norm side,internalPositive norm side⟩
end SingularProduct
