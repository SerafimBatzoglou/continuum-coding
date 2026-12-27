import SingularCollect
import SingularJoint
noncomputable section
open scoped Flypitch bSet
namespace Singular.Ladder
open Continuum SmallName Internal Language Value Cardinal
open Language.Matrix (add add_none add_some)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
open FiniteHeight.Template.Boolean
open FiniteHeight (base)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}

def advance (u a b : Obj P) :=
  (a ∈ᴮ b) ⊓ ⨆ l : Obj P, (l ∈ᴮ u) ⊓ lists b a l
def before (s u a : Obj P) :=
  ⨆ b : Obj P, (b ∈ᴮ s) ⊓ advance u b a
def after (s u a : Obj P) :=
  ⨆ b : Obj P, (b ∈ᴮ s) ⊓ advance u a b
def below (x y : Obj P) := ⨅ z : Obj P, (z ∈ᴮ x)ᶜ ⊔ (z ∈ᴮ y)
def facts (o s k u a : Obj P) :=
  ordinalValue a ⊓ (below a k ⊓ (((a =ᴮ o) ⊔ before s u a) ⊓ after s u a))
def main (o s k u : Obj P) :=
  (o =ᴮ ground P Ordinal.omega0) ⊓ ((o ∈ᴮ s) ⊓
    ((⨅ a : Obj P, (a ∈ᴮ s)ᶜ ⊔ facts o s k u a) ⊓
      ⨅ x : Obj P, (x ∈ᴮ k)ᶜ ⊔ ⨆ a : Obj P, (a ∈ᴮ s) ⊓ (x ∈ᴮ a)))
def exitValue (s f : Obj P) :=
  ⨆ a : Obj P, (a ∈ᴮ s) ⊓ ⨆ b : Obj P, (b ∈ᴮ s) ⊓ ((a ∈ᴮ b) ⊓ inj b a f)

theorem guardValue (v : α → Obj P) (o s k u : α) (cap : Collects K P)
    (sz : Packed K (v o)) :
    truth (guardM o s k u) v = main (v o) (v s) (v k) (v u) := by
  rw [guardM,t_and,truth_omega _ _ (aleph0_le_aleph _) cap sz]
  simp only [main,facts,below,after,before,advance,stepM,Language.Matrix.subset,truth_or,
    truth_exists,truth_ordinal,list_truth,truth,add_none,add_some]
  rfl

theorem escapeValue (v : α → Obj P) (s f : α) :
    truth (escapeM s f) v = exitValue (v s) (v f) := by
  simp only [escapeM,exitValue,truth_exists,t_and,t_mem,truth_inj,inj,add_none,add_some]

variable {o s k u a b : Obj P}

def NoExit (s : Obj P) (p : P) :=
  ∀ f : Obj P, Packed K f → ∀ q ≤ p, ¬(exitValue s f).atCond q

theorem found {f : Obj P} (ha : (a ∈ᴮ s).atCond p) (hb : (b ∈ᴮ s).atCond p)
    (m : (a ∈ᴮ b).atCond p) (t : (inj b a f).atCond p) :
    (exitValue s f).atCond p := by
  apply (some_at ..).mpr
  intro q l
  refine ⟨q,le_rfl,a,Value.down _ l ha,(some_at ..).mpr ?_⟩
  intro r d
  exact ⟨r,le_rfl,b,Value.down _ (d.trans l) hb,Value.down _ (d.trans l) m,Value.down _ (d.trans l) t⟩

theorem memberFacts (g : (main o s k u).atCond p) (l : q ≤ p)
    (m : (a ∈ᴮ s).atCond q) : (facts o s k u a).atCond q :=
  (imp_at ..).mp ((all_at ..).mp g.2.2.1 _) q l m

abbrev lvl (P : Type) [Preorder P] [Nonempty P] (n : ℕ) := ground P (base n).ord

theorem advanceEq (cap : Collects K P) (lev : FiniteLevels P) (ps : Packed K s)
    (g : (main o s k u).atCond p) (no : NoExit s p)
    (l : q ≤ p) (ha : (a ∈ᴮ s).atCond q) (hb : (b ∈ᴮ s).atCond q)
    (t : (advance u a b).atCond q) {n : ℕ} (eq : (a =ᴮ lvl P n).atCond q) :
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
  rw [← FiniteHeight.succ]
  apply next_card (aleph0_le_aleph _) lev cap
    (aleph_le_aleph.mpr (Ordinal.natCast_lt_omega0 n).le) (ps.child y)
    (Value.down _ wq eq) (memberFacts g (wq.trans l) mz).1 lz
  intro h ph r' dl u'
  exact no h ph _ (dl.trans (wq.trans l))
    (found (Value.down _ (dl.trans wq) ha) (Value.down _ dl mz) (Value.down _ dl lt) u')

theorem level0 : lvl P 0 = ground P Ordinal.omega0 := by
  rw [lvl,FiniteHeight.base0,ord_aleph0]

theorem contain (cap : Collects K P) (lev : FiniteLevels P) (ps : Packed K s)
    (g : (main o s k u).atCond p) (no : NoExit s p) (n : ℕ) :
    (lvl P n ∈ᴮ s).atCond p := by
  induction n with
  | zero => rw [level0]; exact mem_subst g.1 (eq_refl _ _) g.2.1
  | succ n ih =>
    apply Value.regular
    intro q l
    obtain ⟨r,d,b,e,t⟩ := (some_at ..).mp (memberFacts g le_rfl ih).2.2.2 q l
    have eq := advanceEq cap lev ps g no (d.trans l) (Value.down _ (d.trans l) ih)
      e t (n := n) (eq_refl _ _)
    exact ⟨r,d,mem_subst eq (eq_refl _ _) e⟩

theorem admitted (cap : Collects K P) (lev : FiniteLevels P) (ps : Packed K s)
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
    exact ⟨v,vt.trans tq,n+1,advanceEq cap lev ps g no (vt.trans (tq.trans l))
      (Value.down _ vt hb) (Value.down _ (vt.trans tq) ha) (Value.down _ vt step) k⟩

theorem only (cap : Collects K P) (lev : FiniteLevels P) (ps : Packed K s)
    (g : (main o s k u).atCond p) (no : NoExit s p)
    (l : q ≤ p) (ha : (a ∈ᴮ s).atCond q) :
    ∃ r ≤ q, ∃ n, (a =ᴮ lvl P n).atCond r := by
  have inf : ℵ₀ ≤ K := aleph0_le_aleph _
  have ord := (Internal.ordinal_iff ..).mp (memberFacts g l ha).1
  have dom := domain_transitive inf cap q s a q le_rfl (ps.in_domain inf cap le_rfl q) ha
  obtain ⟨w,d,β,_,e⟩ := (mem_ground ..).mp (small_ord inf cap _ ord dom) q le_rfl
  obtain ⟨r,j,h⟩ := admitted cap lev ps g no (d.trans l) (Value.down _ d ha) β e
  exact ⟨r,j.trans d,h⟩

theorem normalize (cap : Collects K P) (lev : FiniteLevels P) (ps : Packed K s)
    (g : (main o s k u).atCond p) (no : NoExit s p) :
    (k =ᴮ ground P K.ord).atCond p := by
  apply (Internal.eq_iff ..).mpr
  intro x q l
  constructor
  · intro h
    apply Value.regular
    intro r z
    obtain ⟨w,d,a,m,v⟩ := (some_at ..).mp ((imp_at ..).mp
      ((all_at ..).mp g.2.2.2 x) q l h) r z
    obtain ⟨t,j,n,e⟩ := only cap lev ps g no (d.trans (z.trans l)) m
    have mem := mem_subst (eq_refl _ _) e (Value.down _ j v)
    have lt : (base n).ord < K.ord :=
      ord_lt_ord.mpr (aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 _))
    exact ⟨t,j.trans d,ground_transitive K.ord t _ _ t le_rfl (mem_lt lt t) mem⟩
  · intro h
    apply Value.regular
    intro r z
    obtain ⟨w,d,β,lt,e⟩ := (mem_ground ..).mp h r z
    have small := lt_ord.mp lt
    rw [show K = _ from aleph_limit Ordinal.isSuccLimit_omega0,
      lt_ciSup_iff' Cardinal.bddAbove_of_small] at small
    obtain ⟨⟨i,hi⟩,small⟩ := small
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hi
    have m := (memberFacts g le_rfl (contain cap lev ps g no n)).2.1
    exact ⟨w,d,(imp_at ..).mp ((all_at ..).mp m x) w (d.trans (z.trans l))
      (mem_subst (eq_flip e) (eq_refl _ _) (mem_lt (lt_ord.mpr small) w))⟩

end Singular.Ladder
end
