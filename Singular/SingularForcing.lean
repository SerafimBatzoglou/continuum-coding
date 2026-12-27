import SingularSize
/-! One forcing preorder with its size and preservation bounds, dense
    separated columns, exact branch pattern, and node decisions. -/
namespace SingularProduct
open Continuum Cardinal Set Ordinal
open Singular (K)
variable {T : Trees} {n : ℕ} {i : Labels n} {p : Visible T}

theorem decideOther (ξ : Bits) (b : Bool) (no : ¬ bit T ξ b p.out) :
    ∃ q ≤ p, bit T ξ (!b) q.out := by
  cases e : p.out.2.val ξ with
  | none =>
    obtain ⟨s,l,d,_⟩ := put p.out.2 ξ (!b) e
    exact ⟨⟨(p.out.1,s)⟩,(showPart T).mono (show (p.out.1,s) ≤ p.out from ⟨le_rfl,l⟩),d⟩
  | some v =>
    have ne : v ≠ b := fun eq => no (e.trans (congrArg some eq))
    have eq : v = !b := by cases v <;> cases b <;> simp_all
    exact ⟨p,le_rfl,e.trans (congrArg some eq)⟩

theorem visibleBit (ξ : Bits) (b : Bool) {q : Visible T} (l : q ≤ p)
    (h : bit T ξ b p.out) : bit T ξ b q.out := by
  have e := l _ (.digit ξ b) (fun r k => ⟨r,le_rfl,bitDown ξ b p.out r k h⟩)
  by_contra no
  obtain ⟨s,k,d⟩ := decideOther ξ b no
  have a := k _ (.digit ξ b) e
  obtain ⟨t,u,v⟩ := a s.out le_rfl
  have bad := Option.some.inj ((bitDown _ _ _ _ u d).symm.trans v)
  cases b <;> contradiction

theorem separates (T : Trees) (e : Bits × ℕ ↪ Bits) (x y : Bits) (ne : x ≠ y)
    (p : Visible T) : ∃ q ≤ p, ∃ n, bit T (e (x,n)) true q.out ∧
      bit T (e (y,n)) false q.out := by
  obtain ⟨s,l,n,a,b⟩ := disagree e x y ne p.out.2
  exact ⟨⟨(p.out.1,s)⟩,(showPart T).mono (show (p.out.1,s) ≤ p.out from ⟨le_rfl,l⟩),
    n,a,b⟩

theorem occurs (h : Arithmetic) (g : Forest T) (norm : (T n i).Normal)
    (D : BranchDecisions (T n i) p) : bit T i.1.val i.2 p.out := by
  by_contra no
  obtain ⟨q,l,s⟩ := decideOther _ _ no
  let E : BranchDecisions (T n i) q :=
    ⟨D.D,fun j r k => D.dense j r (k.trans l),D.level,D.unique,D.coherent⟩
  have eq := (decisions h g norm s).1.mp ⟨E⟩
  cases f : i.2 <;> rw [f] at eq <;> contradiction

def DecisionPattern (T : Trees) :=
  ∀ n i (p : Visible T),
    (Nonempty (BranchDecisions (T n i) p) ↔ bit T i.1.val i.2 p.out) ∧
      ∀ D : BranchDecisions (T n i) p, ∀ q ≤ p, ∀ j x,
        (witness D j x).atCond q ↔ Test T n i j x q.out

theorem decisionPattern (h : Arithmetic) (g : Forest T) (norm : ∀ n i, (T n i).Normal) :
    DecisionPattern T := by
  intro n i p
  have a := norm n i
  constructor
  · exact ⟨fun ⟨D⟩ => occurs h g a D,fun d => (decisions h g a d).1.mpr rfl⟩
  · exact fun D => (decisions h g a (occurs h g a D)).2 D

def Properties (T : Trees) :=
  Nonempty (Visible T) ∧ #(Visible T) ≤ ℵ_ (ω+1) ∧
  (∀ ρ, RegularHeight ρ → RegularIn ρ (Visible T)) ∧
  (∀ ξ b (p q : Visible T), q ≤ p → bit T ξ b p.out → bit T ξ b q.out) ∧
  (∃ e : Bits × ℕ ↪ Bits, ∀ x y, x ≠ y → ∀ p : Visible T, ∃ q ≤ p,
    ∃ n, bit T (e (x,n)) true q.out ∧ bit T (e (y,n)) false q.out) ∧
  DecisionPattern T

theorem forForest (h : Arithmetic) (atK : 2^K = Order.succ K) (g : Forest T)
    (norm : ∀ n i, (T n i).Normal) : Properties T := by
  obtain ⟨p⟩ := nonempty T
  obtain ⟨e⟩ := columns
  refine ⟨⟨⟨p⟩⟩,?_,fun _ => allRegular h g atK,fun ξ b _ _ => visibleBit ξ b,
    ⟨e,separates T e⟩,decisionPattern h g norm⟩
  rw [← succ_aleph]
  exact visibleSize h g atK

theorem forcing (h : Arithmetic) (atK : 2^K = Order.succ K) (src : FreeInput) :
    ∃ T : Trees, Forest T ∧ (∀ n i, (T n i).Normal) ∧ Properties T := by
  obtain ⟨T,g,norm,_⟩ := fromFree h src
  exact ⟨T,g,norm,forForest h atK g norm⟩
end SingularProduct
