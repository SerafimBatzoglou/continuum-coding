import SingularAdaptOmega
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

open Ladder (main exitValue advance memberFacts found)
open Language.Matrix (add add_none add_some)
open SmallName.Compiled (t_and t_mem t_eq t_neg)

theorem guardValue (v : α → Obj P) (o s k u : α) (cap : Bounds top P)
    (sz : Packed top (v o)) :
    truth (guardM o s k u) v = main (v o) (v s) (v k) (v u) := by
  rw [guardM,t_and,omega _ _ cap sz]
  simp only [main,Ladder.facts,Ladder.below,Ladder.after,Ladder.before,Ladder.advance,stepM,Language.Matrix.subset,truth_or,
    truth_exists,truth_ordinal,list_truth,truth,add_none,add_some]
  rfl

variable {o s k u a b : Obj P}

def NoExit (s : Obj P) (p : P) :=
  ∀ f : Obj P, Packed top f → ∀ q ≤ p, ¬(exitValue s f).atCond q

theorem advanceEq (cap : Bounds top P) (ps : Packed top s)
    (g : (main o s k u).atCond p) (no : NoExit s p)
    (l : q ≤ p) (ha : (a ∈ᴮ s).atCond q) (hb : (b ∈ᴮ s).atCond q)
    (t : (Ladder.advance u a b).atCond q) {n : ℕ} (eq : (a =ᴮ lvl P n).atCond q) :
    (b =ᴮ lvl P (n+1)).atCond q := by
  apply Value.regular
  intro r d
  obtain ⟨v,i,f,_,ls⟩ := (some_at ..).mp t.2 r d
  obtain ⟨w,j,y,_,e⟩ := (raw_member ..).mp hb v (i.trans d)
  have wq := j.trans (i.trans d)
  let z := bSet.func s y
  have mz : (z ∈ᴮ s).atCond w :=
    mem_subst e (eq_refl _ _) (Value.down _ wq hb)
  have lz : (lists z a f).atCond w := by
    let h := Language.Matrix.listOf Slot.k Slot.x Slot.w
    have cv (x) : truth h (slots x a a f) = lists x a f := list_truth ..
    rw [← cv]
    exact truth_subst _ (v := slots b a a f)
      (by rw [cv]; exact Value.down _ j ls) (fun i => by
        cases i
        · exact e
        all_goals exact eq_refl _ _)
  have lt : (a ∈ᴮ z).atCond w := mem_subst (eq_refl _ _) e (Value.down _ wq t.1)
  refine ⟨w,j.trans i,eq_trans e ?_⟩
  unfold lvl
  apply next_card cap (i := n) (ps.child y)
    (Value.down _ wq eq) (memberFacts g (wq.trans l) mz).1 lz
  intro h ph r' dl u'
  exact no h ph _ (dl.trans (wq.trans l))
    (found (Value.down _ (dl.trans wq) ha) (Value.down _ dl mz) (Value.down _ dl lt) u')

theorem level0 : lvl P 0 = ground P Ordinal.omega0 := by
  rw [lvl,level,ord_aleph0]

theorem contain (cap : Bounds top P) (ps : Packed top s)
    (g : (main o s k u).atCond p) (no : NoExit s p) (n : ℕ) :
    (lvl P n ∈ᴮ s).atCond p := by
  induction n with
  | zero => rw [level0]; exact mem_subst g.1 (eq_refl _ _) g.2.1
  | succ n ih =>
    apply Value.regular
    intro q l
    obtain ⟨r,d,b,e,t⟩ := (some_at ..).mp (memberFacts g le_rfl ih).2.2.2 q l
    have eq := advanceEq cap ps g no (d.trans l) (Value.down _ (d.trans l) ih)
      e t (n := n) (eq_refl _ _)
    exact ⟨r,d,mem_subst eq (eq_refl _ _) e⟩

theorem admitted (cap : Bounds top P) (ps : Packed top s)
    (g : (main o s k u).atCond p) (no : NoExit s p)
    (l : q ≤ p) (ha : (a ∈ᴮ s).atCond q) (β : Ordinal.{0})
    (e : (a =ᴮ ground P β).atCond q) :
    ∃ r ≤ q, ∃ n, (a =ᴮ lvl P n).atCond r := by
  induction β using WellFoundedLT.induction generalizing a q with
  | ind β ih =>
    obtain ⟨r,d,h⟩ := (memberFacts g l ha).2.2.1 q le_rfl
    rcases h with oeq|back
    · exact ⟨r,d,0,by rw [level0]; exact eq_trans oeq (Value.down _ (d.trans l) g.1)⟩
    obtain ⟨t,j,b,hb,step⟩ := (some_at ..).mp back r le_rfl
    have tq := j.trans d
    have m := mem_subst (eq_refl _ _) (Value.down _ tq e) step.1
    obtain ⟨w,z,γ,lt,eq⟩ := (mem_ground ..).mp m t le_rfl
    obtain ⟨v,y,n,k⟩ := ih γ lt (z.trans (tq.trans l)) (Value.down _ z hb) eq
    have vt := y.trans z
    exact ⟨v,vt.trans tq,n+1,advanceEq cap ps g no (vt.trans (tq.trans l))
      (Value.down _ vt hb) (Value.down _ (vt.trans tq) ha) (Value.down _ vt step) k⟩


end Singular.Signal.Adapt
end
