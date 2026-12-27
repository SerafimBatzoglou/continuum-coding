import SingularAdaptFilled
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt
open Continuum Value Cardinal Set Preparation Preparation.Batch BooleanTest
open Iteration.Prescribe (compose)
local notation "H₁" => Continuum.Index ℵ₁
local notation "Ix" => Continuum.Index
variable {P R I J S : Type} [Preorder P] [Preorder R] [Preorder S]
  {π : Projection R P} {p : P} {r : R} {θ ρ κ τ : Cardinal.{0}}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

local notation "height" => Continuum.Preparation.Batch.height

open Singular.Wide.First (band bandSing bandCof baseLt step stepLt nextStep zeroStep reaches)
open StationaryName
open Diagram (O)
variable {n m : ℕ}

variable {a b d x y z : O}

abbrev Table := O → O → Value Ground

def line (a : O) (E : Table) (x y : O) (p : Ground) :=
  x < widthAt a ∧ y < a ∧ (E x y).atCond p

structure Surveys (a : O) (E : Table) : Prop where
  full : ∀ p, Diagram.Present (widthAt a) a (line a E) p
  single : ∀ x y z p, line a E x y p → line a E x z p → y = z

open Diagram (index)

theorem findTable (h : a < limit.ord) : ∃ E, Surveys a E := by
  by_cases nz : 0 < a
  · obtain ⟨H⟩ := (valid h).hits a.ToType (mk_toType a).le
    let c := (Diagram.index a).symm ⟨0,nz⟩
    let I := (Diagram.index (widthAt a)).symm
    let J := (Diagram.index a).symm
    let E : Table := fun x y => if l : x < widthAt a then
      if k : y < a then filled H c (I ⟨x,l⟩) (J ⟨y,k⟩) else ⊥ else ⊥
    have eq {x y} (l : x < widthAt a) (k : y < a) :
        E x y = filled H c (I ⟨x,l⟩) (J ⟨y,k⟩) := by
      dsimp only [E]
      rw [dite_eq_left l,dite_eq_left k]
    refine ⟨E,fun p => ⟨fun {x y _ _} _ m g => ⟨g.1,g.2.1,(E x y).down m g.2.2⟩,
      fun _ g => ⟨g.1,g.2.1⟩,?_,?_⟩,?_⟩
    · intro x l t _
      obtain ⟨u,m,j,g⟩ := filled_left H c (I ⟨x,l⟩) t
      obtain ⟨⟨y,k⟩,rfl⟩ := J.surjective j
      exact ⟨u,m,y,l,k,by rw [eq l k]; exact g⟩
    · intro y k t _
      obtain ⟨u,m,i,g⟩ := filled_right H c (J ⟨y,k⟩) t
      obtain ⟨⟨x,l⟩,rfl⟩ := I.surjective i
      exact ⟨u,m,x,l,k,by rw [eq l k]; exact g⟩
    rintro x y z p ⟨l,k,u⟩ ⟨_,t,v⟩
    rw [eq l k] at u
    rw [eq l t] at v
    exact congrArg Subtype.val (J.injective (filled_single H c _ _ _ u v))
  have empty (x : O) (e : x < a) : False := nz (bot_le.trans_lt e)
  exact ⟨fun _ _ => ⊥,fun _ => ⟨fun _ _ g => (empty _ g.2.1).elim,
    fun _ g => (empty _ g.2.1).elim,fun x l => (empty x (l.trans_le (valid h).small)).elim,
    fun y k => (empty y k).elim⟩,fun _ _ _ _ g => (empty _ g.2.1).elim⟩

def table (a : O) : Table :=
  if h : a < limit.ord then (findTable h).choose else fun _ _ => ⊥

theorem survey (h : a < limit.ord) : Surveys a (table a) := by
  rw [table,dite_eq_left h]
  exact (findTable h).choose_spec

def less (a x z : O) : Value Ground := Value.close fun p =>
  ∃ y w, line a (table a) x y p ∧ line a (table a) z w p ∧ y < w


end Singular.Signal.Adapt
end
