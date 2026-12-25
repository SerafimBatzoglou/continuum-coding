import Continuum.BoardJump

/-! # The named visits in the combined order are clubs -/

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


def written (E : Books κ μ P) (D : Address κ μ → Value P) : Board κ (Sheet E D) :=
  fun i j x => Value.close fun a => (a.ink i j x).atCond a.first

def visitsOf (E : Books κ μ P) (D : Address κ μ → Value P) (b : Address κ μ) :
    Name κ (Sheet E D) :=
  fun i => Value.close fun a => b ∈ a.support ∧ i ≤ a.height ∧ (a.visits b i).atCond a.first

theorem written_single : SingleCell (written E D) := by
  intro i j x y a u v
  obtain ⟨s,l,m⟩ := u a le_rfl
  obtain ⟨t,d,n⟩ := v s l
  have bound := (s.bounded _ le_rfl i j x m).1
  exact t.single _ le_rfl _ _ _ _ ((d.rows i bound j x _ le_rfl).mpr
    (Value.down _ d.first m)) n

theorem at_visit (m : b ∈ a.support) (l : i ≤ a.height) (v : (a.visits b i).atCond a.first) :
    (visitsOf E D b i).atCond a := by
  intro c k
  exact ⟨c,le_rfl,k.supp m,l.trans k.height,
    (k.ends b m i l _ le_rfl).mpr (Value.down _ k.first v)⟩

theorem old_visit (m : b ∈ a.support) (l : i ≤ a.height) (k : c ≤ a)
    (v : (visitsOf E D b i).atCond c) : (a.visits b i).atCond c.first := by
  apply Value.regular
  intro q d
  obtain ⟨s,h,_,_,e⟩ := v _ (c.move_le q d)
  exact ⟨s.first,h.first,((h.trans ((c.move_le q d).trans k)).ends b m i l _ le_rfl).mp e⟩

theorem visit_club (reg : RegularHeight κ) (cp : ClosurePoints κ P)
    (bij : ∀ b p, BijAt p (E b)) (b : Address κ μ) (a : Sheet E D) :
    ClubAt (visitsOf E D b) a := by
  constructor
  · intro i
    apply (some_at ..).mpr
    intro c _
    obtain ⟨s,l,m,h⟩ := activate reg cp bij c b i
    exact ⟨s,l,⟨s.height,h.le⟩,at_visit m le_rfl (s.top b m)⟩
  intro c _ i init app
  apply Value.regular
  intro s l
  obtain ⟨t,k,m,h⟩ := activate reg cp bij s b i
  have back {J : Type} (f : J → Index κ) (lt : ∀ j, f j < i)
      (g : (⨆ j, visitsOf E D b (f j)).atCond c) :
      (⨆ j, t.visits b (f j)).atCond t.first := by
    apply (some_at ..).mpr
    intro q d
    obtain ⟨u,e,j,v⟩ := (some_at ..).mp g _ ((t.move_le q d).trans (k.trans l))
    exact ⟨u.first,e.first,j,old_visit m ((lt j).trans h).le (e.trans (t.move_le q d)) v⟩
  refine ⟨t,k,at_visit m h.le (t.closed b m _ le_rfl i h.le ?_ ?_)⟩
  · exact back (fun j : Iio i => j.val) (fun j => j.property) init
  · intro j d
    exact back (fun v : Ioo j i => v.val) (fun v => v.property.2) (app j d)

end Sheet
end Continuum.Preparation.Batch.TableOrder
end
