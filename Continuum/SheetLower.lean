import Continuum.LimitSheet

/-! # A local lower bound for all active labels in a small coherent family -/

noncomputable section
namespace Continuum.Preparation.Batch.TableOrder
open Cardinal Set Value BooleanTest StationaryName
open BooleanTest.Game (pick_at left_at right_at)
open Iteration.Final (Same)
open FiniteHeight.Values (Jech615)
variable {P : Type} [Preorder P] [Nonempty P] {κ μ : Cardinal.{0}}
    {E : Books κ μ P} {D : Address κ μ → Value P} {p q r : P}
    {h i j : Index κ} {b : Address κ μ} {x y : Bool} {S : Set (Address κ μ)}


namespace Sheet
variable {a c : Sheet E D}


variable {U : Set (Sheet E D)} {d : Sheet E D}

def Beyond (c a : Sheet E D) :=
  Compatible c.first a.first → a.height < c.height ∧ Under c.first c a

theorem Beyond.trans (v : Beyond c a) (l : d ≤ c) : Beyond d a := by
  rintro ⟨q,m,n⟩
  obtain ⟨t,f⟩ := v ⟨q,m.trans l.first,n⟩
  exact ⟨t.trans_le l.height,(under_of_le l).trans (f.down l.first) l.first⟩

theorem Beyond.le (v : Beyond c a) (k : c.first ≤ a.first) : c ≤ a :=
  (v ⟨_,le_rfl,k⟩).2 c.first le_rfl le_rfl k

theorem Coherent.lower (coh : Coherent U) (reg : RegularHeight κ)
    (cp : ClosurePoints κ P) (bij : ∀ b p, BijAt p (E b))
    (sz : #U < κ) (start : a ∈ U) (l : p ≤ a.first) :
    ∃ c : Sheet E D, c.first ≤ p ∧ ∀ x ∈ U, Beyond c x := by
  let B := {h | ∃ q ≤ p, ∀ x ∈ U, Compatible q x.first → x.height ≤ h}
  obtain ⟨t,all⟩ := reg.strict_bound sz (fun x => x.val.height)
  have ne : B.Nonempty := ⟨t,p,le_rfl,fun x m _ => (all ⟨x,m⟩).le⟩
  obtain ⟨h,⟨q,k,b⟩,min⟩ := wellFounded_lt.has_min B ne
  let V := {x ∈ U | Compatible q x.first}
  by_cases ex : ∃ x ∈ V, x.height = h
  · obtain ⟨x,⟨m,r,y,z⟩,eq⟩ := ex
    obtain ⟨c,f,_,g⟩ := jump reg cp bij (x.move r z) Subset.rfl x.small h
    have cr : c.first ≤ r := f.first
    have cx := f.trans (x.move_le r z)
    refine ⟨c,cr.trans (y.trans k),?_⟩
    rintro w u ⟨s,d,e⟩
    have low := b w u ⟨s,d.trans (cr.trans y),e⟩
    refine ⟨low.trans_lt g,?_⟩
    intro v t' j i'
    have sub := coh w u x m (low.trans eq.ge) v i' (t'.trans cx.first)
    exact (move_mono j (t'.trans cx.first) ((c.move_le v j).trans cx)).trans sub
  have low (x) (m : x ∈ V) : x.height < h :=
    (b x m.1 m.2).lt_of_ne (fun e => ex ⟨x,m,e⟩)
  have app (r) (d : r ≤ q) (i) (w : i < h) :
      ∃ s ≤ r, ∃ x ∈ V, s ≤ x.first ∧ i < x.height := by
    have bad : ¬ ∀ x ∈ U, Compatible r x.first → x.height ≤ i :=
      fun g => min i ⟨r,d.trans k,g⟩ w
    push Not at bad
    obtain ⟨x,m,⟨s,f,g⟩,y⟩ := bad
    exact ⟨s,f,x,⟨m,s,f.trans d,g⟩,g,y⟩
  have lim : LimitAt V q h :=
    ⟨fun x m y n => coh x m.1 y n.1,low,app⟩
  have small := (mk_le_mk_of_subset (show V ⊆ U from fun _ m => m.1)).trans_lt sz
  obtain ⟨c,d,t',f⟩ := lim.lower reg cp bij small ⟨a,start,q,le_rfl,k.trans l⟩
  refine ⟨c,d.trans k,?_⟩
  rintro x m ⟨r,e,g⟩
  have mem : x ∈ V := ⟨m,r,e.trans d,g⟩
  exact ⟨(low x mem).trans t',f x mem⟩

end Sheet
end Continuum.Preparation.Batch.TableOrder
end
