import Continuum.SheetPoints

/-! # Short subsets, matrices and collection through the projection -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
variable {P R : Type} [Preorder P] [Preorder R] {κ τ : Cardinal.{0}} {I : Type}
    {p q : P} {a c d : R} {U : Set R}

namespace Ranked
variable {G : Ranked R P κ}

theorem Fuses.short (s : G.Fuses τ) (small : #I < κ)
    (A : I → Value R) (a : R) :
    ∃ c ≤ a, ∃ B : I → Value P, ∀ i, Same c (A i) (pull G.toProjection (B i)) := by
  let F (i : I) (_ : Unit) (c : R) := (A i).atCond c
  obtain ⟨c,l,v⟩ := meets_short s a small (fun i => Settled (F i))
    (fun i x _ => settle (F i) x)
  choose f g m using v
  let B (i) := Value.close ((f i).reports (F i) ())
  refine ⟨c,l,B,fun i d k => ⟨?_,?_⟩⟩
  · intro t p b
    exact confirm (F := F i) (fun _ _ _ _ _ _ _ => rfl) (g i) (m i) l k (j := ()) t b
  · intro t
    apply Value.regular
    intro y e
    have yc := e.trans k
    obtain ⟨p,b,x,u,h,z,w,o⟩ := t (G.proj y) (G.mono e)
    obtain ⟨u',r,d'⟩ := G.lift y p b
    have sub := ((m i x u).trans yc ⟨p,b,h⟩).2 u' r (d'.trans h)
    exact ⟨_,r,Value.down (A i) (sub.trans w) o⟩

theorem Fuses.matrices (s : G.Fuses τ) {ρ : Cardinal.{0}} {J : Type}
    (l : #I < κ) (k : #J < κ) (old : ListsBits P I J ρ) :
    ListsBits R I J ρ := by
  have small : #(I × J) < κ := by
    rw [mk_prod,lift_id,lift_id]
    exact mul_lt_of_lt s.reg.unct.le l k
  obtain ⟨B,all⟩ := old
  refine ⟨fun i j x => pull G.toProjection (B i j x),fun A a => ?_⟩
  obtain ⟨c,d,A',h⟩ := s.short small (Function.uncurry A) a
  obtain ⟨p,t,i,f⟩ := all (fun i j => A' (i,j)) (G.proj c)
  obtain ⟨r,k',l⟩ := G.lift c p t
  refine ⟨_,k'.trans d,i,fun j k z u => ?_⟩
  exact (f j k (G.proj z) ((G.mono u).trans l)).trans (h (j,k) z (u.trans k')).symm

end Ranked
end Continuum.Preparation.Batch
end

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

variable {τ : Cardinal.{0}} {I : Type}

theorem Settings.short (s : Settings E τ) (small : #I < κ)
    (A : I → Value (Sheet E D)) (a : Sheet E D) :
    ∃ c ≤ a, ∃ B : I → Value P, ∀ i, Same c (A i) (pull (prior E D) (B i)) :=
  s.fuses.short small A a

theorem Settings.matrices (s : Settings E τ) {ρ : Cardinal.{0}} {J : Type}
    (l : #I < κ) (k : #J < κ) (old : ListsBits P I J ρ) :
    ListsBits (Sheet E D) I J ρ :=
  (s.fuses (D := D)).matrices l k old

theorem Settings.exact [Nonempty (Sheet E D)] (s : Settings E τ) (mc : Jech615)
    (b : Address κ μ) (x : Bool) :
    readValue (written E D) b x = lit (pull (prior E D) (D b)) x :=
  (records mc s.reg s.cp s.bij).exact s.reg s.current (fun b => moveEnum (prior E D) (E b))
    (fun b _ => (s.bij b _).lift _) b x

end Sheet
end Continuum.Preparation.Batch.TableOrder
end
