import Continuum.SheetShort

/-! # Power lists and collection through the projection -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
variable {P R : Type} [Preorder P] [Preorder R] {κ τ : Cardinal.{0}} {I : Type}
    {p q : P} {a c d : R} {U : Set R}

namespace Ranked
variable {G : Ranked R P κ}

theorem Fuses.keep (s : G.Fuses τ) {ρ ν : Cardinal.{0}} (sz : ρ < κ)
    (old : Enumerates P ρ ν) : Enumerates R ρ ν := by
  obtain ⟨f,h⟩ := old
  refine ⟨fun j k => pull G.toProjection (f j k),fun A a => ?_⟩
  obtain ⟨c,l,B,e⟩ := s.short ((mk_ord_toType _).trans_lt sz) A a
  obtain ⟨p,d,j,v⟩ := h B (G.proj c)
  obtain ⟨r,k,o⟩ := G.lift c p d
  exact ⟨_,k.trans l,j,fun i z m =>
    (v i (G.proj z) ((G.mono m).trans o)).trans (e i z (m.trans k)).symm⟩

theorem Fuses.collect (s : G.Fuses τ) {ν : Cardinal.{0}}
    (le : ν ≤ τ) (coll : CollectsAt ν P) : CollectsAt ν R := by
  intro I small S a
  let F (i : I) (_ : Unit) (c : R) := c ∈ S i
  have sz := (small.trans le).trans_lt ((Order.lt_succ _).trans_eq s.succ.symm)
  obtain ⟨c,l,v⟩ := meets_short s a sz (fun i => Settled (F i))
    (fun i x _ => settle (F i) x)
  choose f meet m using v
  let W i := {p | (f i).reports (F i) () p}
  obtain ⟨p,d,T,sub,t,pred⟩ := coll I small W (G.proj c)
  choose x label low y below mem using fun i (j : T i) => show
    ∃ x ∈ (f i).labels, j.val ≤ (G.proj x) ∧ ∃ y, x ≤ y ∧ F i () y from sub i j.property
  obtain ⟨v,f',o⟩ := G.lift c p d
  refine ⟨_,f'.trans l,fun i => range (y i),?_,
    fun i => mk_range_le.trans (t i),?_⟩
  · rintro i _ ⟨j,rfl⟩
    exact mem i j
  intro i z k g
  have zc := k.trans f'
  obtain ⟨q,b,h⟩ := confirm (F := F i) (fun _ _ _ _ _ _ _ => rfl) (meet i)
    (m i) l zc (j := ()) g (le_refl (G.proj z))
  obtain ⟨r,n,u,e,w⟩ := pred i q (b.trans ((G.mono k).trans o)) h
  let j : T i := ⟨r,n⟩
  have uz := e.trans b
  have ux := w.trans (low i j)
  obtain ⟨a',k',z'⟩ := G.lift z u uz
  have bound := ((m i _ (label i j)).trans zc ⟨u,uz,ux⟩).2 a' k' (z'.trans ux)
  exact ⟨_,mem_range_self j,_,k',bound.trans (below i j)⟩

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

theorem Settings.keep (s : Settings E τ) {ρ ν : Cardinal.{0}} (sz : ρ < κ)
    (old : Enumerates P ρ ν) : Enumerates (Sheet E D) ρ ν :=
  (s.fuses (D := D)).keep sz old

theorem Settings.collect (s : Settings E τ) {ν : Cardinal.{0}}
    (le : ν ≤ τ) (coll : CollectsAt ν P) : CollectsAt ν (Sheet E D) :=
  (s.fuses (D := D)).collect le coll

end Sheet
end Continuum.Preparation.Batch.TableOrder
end
