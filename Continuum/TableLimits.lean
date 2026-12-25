import Continuum.TableLift

/-! # Closing the table step over any lower bound in the first forcing -/

noncomputable section
namespace Continuum.Table
open Cardinal Set Value BooleanTest
variable {ρ κ μ : Cardinal.{0}} {P R I : Type} [Preorder P] [Preorder R]
    {d : Address ρ → Value P} {a b : Address ρ → Bool}

namespace Step
variable {u v : Step d} {x : P}

def decided (d : Address ρ → Value P) (x : P) :=
  {i | (lit (d i) (colour d x i)).atCond x}

/-- Discarding visits outside the decided set preserves all ink. -/
def trim (x : P) (w : Cond (colour d x)) : Step d where
  first := x
  tab := {
    ink := w.ink
    visits := fun i => {y ∈ w.visits i | i ∈ decided d x}
    small := w.small
    functional := w.functional
    writes := fun i y h => w.writes i y h.1
    height := w.height
    few := (mk_le_mk_of_subset (show {i | {y ∈ w.visits i | i ∈ decided d x}.Nonempty}
      ⊆ w.support from fun i ⟨y,m,_⟩ => ⟨y,m⟩)).trans_lt w.few
    bound := w.bound
    closed := by
      rintro i s sub ⟨y,hy⟩ dir z lub
      exact ⟨w.closed i (fun _ h => (sub h).1) ⟨y,hy⟩ dir lub,(sub hy).2⟩
    top := fun i ⟨y,m,a⟩ => ⟨w.top i ⟨y,m⟩,a⟩
    separates := fun i ⟨y,m,_⟩ j ⟨z,k,_⟩ => w.separates i ⟨y,m⟩ j ⟨z,k⟩ }
  fixed _ h := h.choose_spec.2

theorem trim_le (l : x ≤ u.first) {w : Cond (colour d x)}
    (h : w ≤ (u.move x l).tab) : trim x w ≤ u := by
  refine ⟨l,h.height,h.rows,?_⟩
  intro i m y b
  have dec : i ∈ decided d x := by
    have c := Value.down _ l (u.fixed i m)
    unfold decided
    rw [mem_ofPred_eq,colour_eq c]
    exact c
  exact (and_iff_left dec).trans (h.ends i m y b)

theorem common (reg : RegularHeight ρ) (f : I → Step d) (small : #I < ρ)
    (dir : Directed (· ≥ ·) f) (l : ∀ i, x ≤ (f i).first) :
    ∃ z : Step d, z.first = x ∧ ∀ i, z ≤ f i := by
  let g (i : I) : Cond (colour d x) := ((f i).move x (l i)).tab
  have dg : Directed (· ≥ ·) g := by
    intro i j
    obtain ⟨k,a,b⟩ := dir i j
    exact ⟨k,⟨a.2.height,a.2.rows,a.2.ends⟩,⟨b.2.height,b.2.rows,b.2.ends⟩⟩
  obtain ⟨w,h⟩ := Cond.lower g dg reg small
  exact ⟨trim x w,rfl,fun i => trim_le (l i) (h i)⟩

theorem closed (reg : RegularHeight ρ) (cl : ShortClosed ρ P) : ShortClosed ρ (Step d) := by
  intro i f h
  obtain ⟨x,l⟩ := cl i (fun j => (f j).first) (fun _ _ a => (h a).1)
  obtain ⟨z,_,k⟩ := common reg f (Index.small i) h.directed_ge l
  exact ⟨z,k⟩

theorem size (reg : RegularHeight ρ) (le : ρ ≤ κ) (eq : Order.succ κ = μ)
    (pow : μ ^ κ = μ) (sz : #P ≤ μ) : #(Step d) ≤ μ := by
  let f (u : Step d) : Σ x : P, Cond (colour d x) := ⟨u.first,u.tab⟩
  have inj : Function.Injective f := by
    rintro ⟨p,v,h⟩ ⟨q,w,k⟩ e
    obtain ⟨rfl,rfl⟩ := Sigma.mk.inj e
    rfl
  refine (mk_le_of_injective inj).trans ?_
  rw [mk_sigma]
  apply (sum_le_mk_mul_iSup _).trans
  exact (mul_le_mul' sz (ciSup_le' (fun i => Preparation.table reg le eq pow _))).trans_eq
    (mul_eq_self (reg.unct.le.trans (le.trans ((Order.le_succ _).trans_eq eq))))

end Step

end Continuum.Table
end
