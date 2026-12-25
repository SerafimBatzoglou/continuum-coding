import Continuum.MixRows

/-! # Preservation of closed visits and marked cells at a limit of named tables -/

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

theorem visit_below (m : (visitAt U h b i).atCond q) : i ≤ h := by
  rw [visitAt] at m
  split at m
  · exact le_of_lt ‹i < h›
  split at m
  · exact le_of_eq ‹i = h›
  exact False.elim m

theorem LimitAt.closed (u : LimitAt U p h) (t : Index κ) :
    ClosedTo p t (visitAt U h b) := by
  intro q l i _ init app
  have low : i ≤ h := by
    by_contra! ht
    obtain ⟨r,d,k,v⟩ := (some_at ..).mp (app h ht) q le_rfl
    exact k.property.1.not_ge (visit_below v)
  apply Value.regular
  intro r d
  obtain ⟨s,e,j,m⟩ := (some_at ..).mp init r d
  rw [visitAt,ite_eq_left (lt_of_lt_of_le j.property low)] at m
  obtain ⟨v,g,a,f,k,w,_,_⟩ := m s le_rfl
  have vr := g.trans e
  rcases low.eq_or_lt with rfl|lt
  · rw [visitAt,ite_eq_right (lt_irrefl _),ite_eq_left rfl]
    exact ⟨v,vr,fun z y => ⟨z,le_rfl,a,f,y.trans k,w⟩⟩
  obtain ⟨z,y,c,n,o,big,ca⟩ := u.later ((vr.trans d).trans l) f k lt
  have mem : b ∈ c.support := ca.supp w
  have back {J : Type} (F : J → Index κ) (sm : ∀ j, F j < i)
      (hit : (⨆ j, visitAt U h b (F j)).atCond q) : (⨆ j, c.visits b (F j)).atCond z := by
    apply (some_at ..).mpr
    intro v' l'
    obtain ⟨s',d',j',m'⟩ := (some_at ..).mp hit v' (l'.trans (y.trans (vr.trans d)))
    exact ⟨s',d',j',(u.visit n (d'.trans (l'.trans o)) mem ((sm j').trans big).le).mp m'⟩
  refine ⟨z,y.trans vr,(u.visit n o mem big.le).mpr (c.closed b mem z o i big.le ?_ ?_)⟩
  · exact back (fun j : Iio i => j.val) (fun j => j.property) init
  · intro j d
    exact back (fun k : Ioo j i => k.val) (fun k => k.property.2) (app j d)

theorem LimitAt.mark (u : LimitAt U p h)
    (g : (visitAt U h b i).atCond q)
    (o : (column (E b) i j).atCond q) (e : (lit (D b) x).atCond q) :
    (inkAt U h i j x).atCond q := by
  rcases (visit_below g).eq_or_lt with rfl|t
  · rw [visitAt,ite_eq_right (lt_irrefl _),ite_eq_left rfl] at g
    rw [inkAt,ite_eq_right (lt_irrefl _),ite_eq_left rfl]
    exact pick_at b ⟨g,o,e⟩
  rw [visitAt,ite_eq_left t] at g
  apply Value.regular
  intro r l
  obtain ⟨s,k,a,f,d,w,v,m⟩ := g r l
  exact ⟨s,k,(u.ink f d v).mpr
    (a.mark b w i v s d m j x (Value.down _ (k.trans l) o) (Value.down _ (k.trans l) e))⟩

end Sheet
end Continuum.Preparation.Batch.TableOrder
end
