import Continuum.StageTruth
import Continuum.ClosedPoints

/-! # Table conditions whose address bits are names from the earlier forcing -/

noncomputable section
namespace Continuum.Table
open Cardinal Set Value BooleanTest
variable {ρ κ μ : Cardinal.{0}} {P R I : Type} [Preorder P] [Preorder R]
    {d : Address ρ → Value P} {a b : Address ρ → Bool}

/-- End extension ignores values at all inactive addresses. -/
structure Follows (v : Cond b) (u : Cond a) : Prop where
  height : u.height ≤ v.height
  rows : ∀ c : Cell ρ, c.1 ≤ u.height → (c ∈ v.ink ↔ c ∈ u.ink)
  ends : ∀ i ∈ u.support, ∀ x ≤ u.height, x ∈ v.visits i ↔ x ∈ u.visits i

theorem Follows.support {v : Cond b} {u : Cond a} (h : Follows v u) :
    u.support ⊆ v.support := by
  rintro i ⟨x,hx⟩
  exact ⟨x,(h.ends i ⟨x,hx⟩ x (u.below hx)).mpr hx⟩

theorem Follows.trans {c : Address ρ → Bool} {w : Cond c} {v : Cond b} {u : Cond a}
    (h : Follows w v) (k : Follows v u) : Follows w u :=
  ⟨k.height.trans h.height,fun _ hx => (h.rows _ (hx.trans k.height)).trans (k.rows _ hx),
    fun i m _ hx => (h.ends i (k.support m) _ (hx.trans k.height)).trans (k.ends i m _ hx)⟩

theorem follows_le {v u : Cond a} (h : v ≤ u) : Follows v u :=
  ⟨h.height,h.rows,h.ends⟩

def Cond.relabel (w : Cond a) (b : Address ρ → Bool) (e : ∀ i ∈ w.support, a i = b i) :
    Cond b where
  ink := w.ink
  visits := w.visits
  small := w.small
  functional := w.functional
  writes i x h := by
    change (x,column (enumeration i) x,b i) ∈ w.ink
    rw [← e i ⟨x,h⟩]
    exact w.writes i x h
  height := w.height
  few := w.few
  bound := w.bound
  closed := w.closed
  top := w.top
  separates := w.separates

def colour (d : Address ρ → Value P) (p : P) (i : Address ρ) : Bool := by
  classical
  exact decide ((d i).atCond p)

theorem colour_eq {x : P} {i : Address ρ} {t : Bool} (h : (lit (d i) t).atCond x) :
    colour d x i = t := by
  classical
  unfold colour
  cases t
  · exact decide_eq_false (fun a => h _ le_rfl a)
  · exact decide_eq_true h

structure Step (d : Address ρ → Value P) where
  first : P
  tab : Cond (colour d first)
  fixed : ∀ i ∈ tab.support, (lit (d i) (colour d first i)).atCond first

namespace Step
variable {u v : Step d}

instance : Preorder (Step d) where
  le v u := v.first ≤ u.first ∧ Follows v.tab u.tab
  le_refl u := ⟨le_rfl,follows_le le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1,h.2.trans k.2⟩

def move (u : Step d) (x : P) (l : x ≤ u.first) : Step d where
  first := x
  tab := u.tab.relabel (colour d x) (fun i m => (colour_eq (Value.down _ l (u.fixed i m))).symm)
  fixed i m := by
    have h := Value.down _ l (u.fixed i m)
    rw [colour_eq h]
    exact h

theorem move_le (u : Step d) (x : P) (l : x ≤ u.first) : u.move x l ≤ u :=
  ⟨l,le_rfl,fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩

def prior (d : Address ρ → Value P) : Projection (Step d) P where
  proj := Step.first
  mono _ _ h := h.1
  lift u x l := ⟨u.move x l,move_le u x l,le_rfl⟩

end Step

end Continuum.Table
end
