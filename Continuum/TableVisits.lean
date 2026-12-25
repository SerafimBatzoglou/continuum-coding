import Continuum.TableLimits

/-! # The generic table over named bits and its clubs of visits -/

noncomputable section
namespace Continuum.Table
open Cardinal Set Value BooleanTest
variable {ρ κ μ : Cardinal.{0}} {P R I : Type} [Preorder P] [Preorder R]
    {d : Address ρ → Value P} {a b : Address ρ → Bool}

namespace Step
open StationaryName

theorem activate (reg : RegularHeight ρ) (u : Step d) (i : Address ρ) (k : Index ρ) :
    ∃ v ≤ u, i ∈ v.tab.support ∧ k < v.tab.height := by
  obtain ⟨x,l,m⟩ := Value.casesAt (d i) u.first
  have t : i ∈ decided d x := by
    obtain ⟨b,g⟩ : ∃ b, (lit (d i) b).atCond x := m.elim (fun e => ⟨true,e⟩) (fun e => ⟨false,e⟩)
    change (lit (d i) (colour d x i)).atCond x
    rwa [colour_eq g]
  obtain ⟨w,e,⟨a,h⟩,lt⟩ := Cond.activate reg (u.move x l).tab i k
  exact ⟨trim x w,trim_le l e,⟨a,h,t⟩,lt⟩

def written (d : Address ρ → Value P) (x y : Index ρ) (v : Bool) : Value (Step d) :=
  close fun p => (x,y,v) ∈ p.tab.ink

def visited (d : Address ρ → Value P) (b : Address ρ) : Name ρ (Step d) :=
  fun x => close fun p => x ∈ p.tab.visits b

theorem unique_value {p : Step d} {x y : Index ρ} {v w : Bool}
    (a : (written d x y v).atCond p) (b : (written d x y w).atCond p) : v = w := by
  obtain ⟨q,l,hq⟩ := a p le_rfl
  obtain ⟨r,k,hr⟩ := b q l
  exact r.tab.functional x y v w ((k.2.rows _ (q.tab.bound _ hq)).mpr hq) hr

theorem visit_bit (i : Address ρ) (x : Index ρ) (b : Bool) :
    visited d i x ⊓ pull (prior d) (lit (d i) b) ≤ written d x (column (enumeration i) x) b := by
  intro p m q l
  obtain ⟨r,k,h⟩ := m.1 q l
  refine ⟨r,k,?_⟩
  have e := colour_eq (d := d) (i := i) (Value.down _ (k.trans l).1 m.2)
  rw [← e]
  exact r.tab.writes i x h

theorem visit_club (reg : RegularHeight ρ) (b : Address ρ) (p : Step d) :
    ClubAt (visited d b) p := by
  constructor
  · intro i
    apply (some_at ..).mpr
    intro q _
    obtain ⟨r,l,m,h⟩ := activate reg q b i
    exact ⟨r,l,⟨r.tab.height,h.le⟩,fun s k =>
      ⟨s,le_rfl,(k.2.ends b m _ le_rfl).mpr (r.tab.top b m)⟩⟩
  intro q _ i init many s sq
  obtain ⟨r,rs,m,h⟩ := activate reg s b i
  have rq := rs.trans sq
  have old {j} (lt : j < i) {w : Step d} (l : w ≤ r) (e : (visited d b j).atCond w) :
      j ∈ r.tab.visits b := by
    obtain ⟨z,k,g⟩ := e w le_rfl
    exact ((k.trans l).2.ends b m j (lt.trans h).le).mp g
  obtain ⟨w,l,j,g⟩ := (some_at ..).mp init r rq
  let t := r.tab.visits b ∩ Iio i
  have ne : t.Nonempty := ⟨j.val,old j.property l g,j.property⟩
  refine ⟨r,rs,r.tab.closed b (show t ⊆ r.tab.visits b from inter_subset_left) ne
    (Table.directed t) ?_⟩
  refine ⟨fun a ha => (show a < i from ha.2).le,?_⟩
  intro a ha
  by_contra! lt
  obtain ⟨z,k,v,hv⟩ := (some_at ..).mp (many a lt) r rq
  exact v.property.1.not_ge (ha (show v.val ∈ t from
    ⟨old v.property.2 k hv,v.property.2⟩))

end Step

end Continuum.Table
end
