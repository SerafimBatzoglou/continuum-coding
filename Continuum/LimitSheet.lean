import Continuum.LimitVisits

/-! # A common extension on a cone for a coherent family at a limit height -/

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

theorem supports_small (reg : RegularHeight κ) (sz : #U < κ) : #(supports U) < κ :=
  (card_iUnion_lt_iff_forall_of_isRegular reg.reg sz).mpr (fun a => a.val.small)

theorem limit_bound (reg : RegularHeight κ) (cp : ClosurePoints κ P)
    (bij : ∀ b p, BijAt p (E b)) (sz : #U < κ) (p : P) (h : Index κ) :
    ∃ q ≤ p, ∃ t, ∀ r ≤ q, ∀ i j x, (inkAt U h i j x).atCond r → j < t := by
  obtain ⟨t,g⟩ := reg.strict_bound sz (fun a => a.val.limit)
  obtain ⟨q,l,v,f⟩ := assignment_bound (D := D) reg cp bij (supports_small reg sz) h p
  refine ⟨q,l,max t v,fun r k i j x m => ?_⟩
  by_cases lt : i < h
  · rw [inkAt,ite_eq_left lt] at m
    obtain ⟨s,_,a,e,d,w⟩ := m r le_rfl
    exact ((a.bounded s d i j x w).2.trans (g ⟨a,e⟩)).trans_le (le_max_left _ _)
  by_cases eq : i = h
  · subst i
    rw [inkAt,ite_eq_right (lt_irrefl _),ite_eq_left rfl] at m
    exact (f r k j x (row_bound m)).trans_le (le_max_right _ _)
  rw [inkAt,ite_eq_right lt,ite_eq_right eq] at m
  exact False.elim m

theorem LimitAt.lower (u : LimitAt U p h) (reg : RegularHeight κ)
    (cp : ClosurePoints κ P) (bij : ∀ b p, BijAt p (E b))
    (sz : #U < κ) (ne : U.Nonempty) :
    ∃ c : Sheet E D, c.first ≤ p ∧ h < c.height ∧ ∀ a ∈ U, Under c.first c a := by
  obtain ⟨a,m⟩ := ne
  obtain ⟨q,l,t,f⟩ := limit_bound reg cp bij sz p h
  have small := supports_small reg sz
  obtain ⟨r,k,i,d,sep,j,v⟩ := new_row (D := D) reg cp bij small q h
  let z : Prefix E D q (supports U) i := {
    limit := t
    ink := inkAt U h
    visits := visitAt U h
    bounded := fun s e y _ => f s e y
    single := fun s e _ _ _ _ _ => u.single bij ⟨_,u.low a m⟩ (e.trans l)
    closed := fun _ _ y _ s e => u.closed y s (e.trans l)
    mark := fun _ _ _ _ _ _ g _ _ => u.mark g }
  refine ⟨z.finish bij small k sep j v,k.trans l,d,?_⟩
  intro c n s e _ g
  have lt := (u.low c n).trans d
  refine ⟨g,fun b w => mem_iUnion.mpr ⟨⟨c,n⟩,w⟩,lt.le,?_,?_⟩
  · intro y low a' x r' w
    change (z.row y a' x).atCond r' ↔ _
    rw [Prefix.row,ite_eq_left (low.trans_lt lt)]
    exact u.ink n (w.trans g) low
  · intro b w y low r' w'
    change (z.visit b y).atCond r' ↔ _
    rw [Prefix.visit,ite_eq_left (low.trans_lt lt)]
    exact u.visit n (w'.trans g) w low

end Sheet
end Continuum.Preparation.Batch.TableOrder
end
