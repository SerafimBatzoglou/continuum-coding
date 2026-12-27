import SingularAdaptGuard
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

open SmallName Internal Language
open FiniteHeight.Template.Boolean
variable [Nonempty P] {q : P} {α : Type}

open Ladder (main memberFacts)
variable {o s k u a b : Obj P}

theorem only (cap : Bounds top P) (ps : Packed top s)
    (g : (main o s k u).atCond p) (no : NoExit s p)
    (l : q ≤ p) (ha : (a ∈ᴮ s).atCond q) :
    ∃ r ≤ q, ∃ n, (a =ᴮ lvl P n).atCond r := by
  obtain ⟨t,d,j,_,u⟩ := (raw_member ..).mp ha q le_rfl
  have m := mem_subst u (eq_refl _ _) (Value.down _ d ha)
  have ord := (memberFacts g (d.trans l) m).1
  obtain ⟨w,b,β,_,e⟩ := (mem_ground ..).mp (cap.ordinal (ps.child j) ord) t le_rfl
  obtain ⟨r,f,h⟩ := admitted cap ps g no ((b.trans d).trans l)
    (Value.down _ (b.trans d) ha) β (eq_trans (Value.down _ b u) e)
  exact ⟨r,f.trans (b.trans d),h⟩

theorem normalize (cap : Bounds top P) (ps : Packed top s)
    (g : (main o s k u).atCond p) (no : NoExit s p) :
    (k =ᴮ ground P top.ord).atCond p := by
  apply (Internal.eq_iff ..).mpr
  intro x q l
  constructor
  · intro h
    apply Value.regular
    intro r z
    obtain ⟨w,d,a,m,v⟩ := (some_at ..).mp ((imp_at ..).mp
      ((all_at ..).mp g.2.2.2 x) q l h) r z
    obtain ⟨t,j,n,e⟩ := only cap ps g no (d.trans (z.trans l)) m
    have mem := mem_subst (eq_refl _ _) e (Value.down _ j v)
    have lt : (level n).ord < top.ord :=
      ord_lt_ord.mpr (short n)
    exact ⟨t,j.trans d,ground_transitive top.ord t _ _ t le_rfl (mem_lt lt t) mem⟩
  · intro h
    apply Value.regular
    intro r z
    obtain ⟨w,d,β,lt,e⟩ := (mem_ground ..).mp h r z
    obtain ⟨n,small⟩ := cofinal (lt_ord.mp lt)
    have m := (memberFacts g le_rfl (contain cap ps g no n)).2.1
    exact ⟨w,d,(imp_at ..).mp ((all_at ..).mp m x) w (d.trans (z.trans l))
      (mem_subst (eq_flip e) (eq_refl _ _) (mem_lt (lt_ord.mpr small) w))⟩


end Singular.Signal.Adapt
end
