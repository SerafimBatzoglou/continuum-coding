module

public import Continuum.StationaryName

/-! # The generic table and its club of correct rows, in Boolean form -/

@[expose] public section
noncomputable section
namespace Continuum.Table.Cond
open Cardinal Set Value StationaryName

variable {ρ : Cardinal.{0}} (d : Address ρ → Bool)

def written (x y : Index ρ) (v : Bool) : Value (Cond d) :=
  close fun p => (x,y,v) ∈ p.ink

def visited (b : Address ρ) : Name ρ (Cond d) :=
  fun x => close fun p => x ∈ p.visits b

theorem unique_value {p : Cond d} {x y : Index ρ} {v w : Bool}
    (a : (written d x y v).atCond p) (b : (written d x y w).atCond p) : v = w := by
  obtain ⟨q,l,hq⟩ := a p le_rfl
  obtain ⟨r,k,hr⟩ := b q l
  exact r.functional x y v w (Ext.ink k hq) hr

theorem visit_bit (b : Address ρ) (x : Index ρ) :
    visited d b x ≤ written d x (column (enumeration b) x) (d b) := by
  intro p m q l
  obtain ⟨r,k,h⟩ := m q l
  exact ⟨r,k,r.writes b x h⟩

theorem visit_club (reg : RegularHeight ρ) (b : Address ρ) (p : Cond d) :
    ClubAt (visited d b) p := by
  constructor
  · intro i
    apply (some_at ..).mpr
    intro q _
    obtain ⟨r,l,m,h⟩ := activate reg q b i
    exact ⟨r,l,⟨r.height,h.le⟩,fun s k => ⟨s,le_rfl,Ext.visits k b (r.top b m)⟩⟩
  intro q _ i init many s sq
  obtain ⟨r,rs,m,h⟩ := activate reg s b i
  have rq := rs.trans sq
  have old {j} (lt : j < i) {w : Cond d} (l : w ≤ r) (e : (visited d b j).atCond w) :
      j ∈ r.visits b := by
    obtain ⟨z,k,g⟩ := e w le_rfl
    exact (Ext.ends (k.trans l) b m j (lt.trans h).le).mp g
  obtain ⟨w,l,j,g⟩ := (some_at ..).mp init r rq
  let t := r.visits b ∩ Iio i
  have ne : t.Nonempty := ⟨j.val,old j.property l g,j.property⟩
  refine ⟨r,rs,r.closed b (show t ⊆ r.visits b from inter_subset_left) ne (Table.directed t) ?_⟩
  refine ⟨fun a ha => (show a < i from ha.2).le,?_⟩
  intro a ha
  by_contra! lt
  obtain ⟨z,k,v,hv⟩ := (some_at ..).mp (many a lt) r rq
  exact v.property.1.not_ge (ha (show v.val ∈ t from
    ⟨old v.property.2 k hv,v.property.2⟩))

end Continuum.Table.Cond
end
