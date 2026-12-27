import OmegaAD.Adjoin
import OmegaAD.Candidate

/-! Boolean truth of a total, strictly increasing rational function
on the whole ground tree, with the ordinary certificate color test. -/
noncomputable section
namespace OmegaAD.Spec
open Continuum Value OmegaAD.Tree Logic
variable {T : Ground} {p q : Cond T} {a b : I} {x y : ℕ} {r s : ℚ}

def graph (T : Ground) (a : I) (x : ℕ) (r : ℚ) : Value (Cond T) :=
  close (fun p => a ≤ p.ht ∧ p.pay a x = r)

theorem realizes (k : a ≤ p.ht) : (graph T a x (p.pay a x)).atCond p :=
  fun _ l => ⟨_,le_rfl,k.trans l.ht,congrFun (l.same a k) x⟩

theorem total (p : Cond T) (a : I) (x : ℕ) :
    (⨆ r, graph T a x r).atCond p := by
  apply (some_at ..).mpr
  intro q _
  obtain ⟨u,l,k,_⟩ := raise q (le_max_left q.ht a)
  exact ⟨u,l,_,realizes ((le_max_right ..).trans_eq k.symm)⟩

theorem joint (e : (graph T a x r).atCond p) (f : (graph T b y s).atCond p) :
    ∃ q ≤ p, a ≤ q.ht ∧ b ≤ q.ht ∧ q.pay a x = r ∧ q.pay b y = s := by
  obtain ⟨u,l,k,g⟩ := e p le_rfl
  obtain ⟨v,m,h,t⟩ := f u l
  exact ⟨v,m.trans l,k.trans m.ht,h,(congrFun (m.same _ k) x).trans g,t⟩

theorem unique (e : (graph T a x r).atCond p) (f : (graph T a x s).atCond p) :
    r = s := by
  obtain ⟨_,_,_,_,g,h⟩ := joint e f
  exact g.symm.trans h

theorem strict (d : T.below a x b y) (e : (graph T a x r).atCond p)
    (f : (graph T b y s).atCond p) : r < s := by
  obtain ⟨q,_,_,k,rfl,rfl⟩ := joint e f
  exact q.strict k d

theorem specializes (T : Ground) :
    ∃ c : Color (Cond T) 1, special (single (T.name (Cond T))) c = ⊤ := by
  obtain ⟨d,h⟩ := exists_surjective_nat ℚ
  refine ⟨fun a v n => graph T a (v 0) (d n),?_⟩
  apply Value.ext
  intro p
  refine iff_of_true ?_ trivial
  simp only [special,all_at,inf_at,imp_at]
  constructor
  · intro a x q _ _
    apply (some_at ..).mpr
    intro t l
    obtain ⟨u,k,r,e⟩ := (some_at ..).mp (total q a (x 0)) t l
    obtain ⟨n,rfl⟩ := h r
    exact ⟨u,k,n,e⟩
  · intro a x b y n q _ t
    exact (strict (T := T) (a := a) (b := b) t.1 t.2.1 t.2.2).false

end OmegaAD.Spec
