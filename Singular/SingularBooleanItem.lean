import SingularLocalCriterion
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.BooleanOrders
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
open FiniteHeight.Transfinite
open SingularProduct.Moving (Stage Scale Wiring Columns select Sep Result)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z U : Obj P} {A B C : Z} {m : Ordinal.{0}}

open Ranks Syntax
open Absolute (getM getEval)
theorem high (m : Ordinal.{0}) : ℵ₀ < Order.succ (aleph m) :=
  (aleph0_le_aleph _).trans_lt (Order.lt_succ _)

def adr (i : Positions m) := i.toOrd.val.toZFSet
theorem bound (i : Positions m) : i.toOrd.val < (Order.succ (aleph m)).ord := by
  rw [succ_aleph]
  exact i.toOrd.property

def ptr (i : Positions m) := Continuum.Index.ofOrd _ (bound i)
def item (i : Positions m) := listing (high m).le (ptr i)

theorem point (i : Positions m) : pt (ptr i) = adr i := by simp [pt,ptr,adr]

theorem onto : Function.Surjective (ptr (m := m)) := by
  intro j
  let u := Continuum.Index.rank j
  have l : u < (aleph (m + 1) : Cardinal.{0}).ord := by
    rw [← succ_aleph]
    exact Continuum.Index.rank_lt j
  let i : Positions m := Ordinal.ToType.mk ⟨u,l⟩
  refine ⟨i,Continuum.Index.rank_inj ?_⟩
  simp only [ptr,Continuum.Index.rank_ofOrd,i,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply]
  rfl

theorem listedAt (i : Positions m) (r : Z) :
    (∃ w, Orders.Gets (aleph m).ord.toZFSet (adr i) r w) ↔ item i = r := by
  rw [Ordering.gets (aleph0_le_aleph m),← point]
  simp only [pt_inj.eq_iff,exists_eq_left,item]

theorem smallItem (i : Positions m) : Tickets.Small (aleph m) (item i) := by
  exact ((site_eq (high m)).mp (listing_mem (high m).le (ptr i))).2

theorem smallAdr (i : Positions m) : Tickets.Small (aleph m) (adr i) := by
  exact smallOrd (aleph0_le_aleph _) (ZFSet.isOrdinal_toZFSet _)
    (Order.lt_succ_iff.mp ((ordMem (ZFSet.isOrdinal_toZFSet _)).mp
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr (bound i))))

theorem ontoItem (l : Singular.LocalGround (aleph m)) (r : Z) (d : Tickets.Small (aleph m) r) : ∃ i : Positions m, item i = r := by
  obtain ⟨j,g⟩ := (Ranks.list_iff (high m).le r).mpr ((site_eq (high m)).mpr
    ⟨l r d,d⟩)
  obtain ⟨i,rfl⟩ := onto j
  exact ⟨i,g⟩

theorem localProgram (l : Singular.LocalGround (aleph m)) (i : Positions m) :
    ∃ w : Param.Space (aleph m), ∃ t : Param.Space (aleph m), Read.run Recipe.origin ∅ w.val w.val t.val ∧
      item i ∈ w.val ∧ Read.run getM (aleph m).ord.toZFSet (adr i) (item i) w.val := by
  let μ := Order.succ (aleph m)
  have site : Local μ (Godel.site μ) := by
    refine ⟨(high m),fun x => (site_eq (high m)).trans ⟨And.right,fun d => ⟨l x d,d⟩⟩⟩
  classical
  let _ : Fintype FiniteHeight.Entry := ⟨{.k,.b,.x},by intro j; cases j <;> simp⟩
  let u := FiniteHeight.entry (aleph m).ord.toZFSet (adr i) (item i)
  have syn : Built (base (FiniteHeight.Entry ⊕ Unit)) (fun w =>
        w (.inl .x) ∈ w (.inr ()) ∧
        Orders.Gets (w (.inl .k)) (w (.inl .b)) (w (.inl .x)) (w (.inr ()))) :=
      both (relMem (Syntax.first _) (Syntax.first _)) (Orders.synGets
        (Syntax.first _) (Syntax.first _) (Syntax.first _) (Syntax.first _))
  have small (slot : FiniteHeight.Entry) : u slot ∈ Godel.site μ := by
    apply (site.domain _).mpr
    change Height.At (Order.succ (aleph m)) _
    cases slot
    · exact (Param.point (aleph0_le_aleph m)).property
    · exact smallAdr i
    · exact smallItem i
  obtain ⟨W,δ,wm,g,⟨f,n,h⟩,e,j,H,q,F,b,G,⟨a₁,b₁,x₁,y₁⟩,z⟩ := (listedAt i _).mpr rfl
  have more {x : Z} (k : x ∈ W) : x ∈ insert (item i) W := ZFSet.mem_insert_iff.mpr (.inr k)
  obtain ⟨w,inW,member,cert⟩ := site.shrink u small syn (insert (item i) W)
    ⟨ZFSet.mem_insert_iff.mpr (.inl rfl),δ,more wm,g,⟨f,more n,h⟩,e,more j,H,more q,F,more b,G,
      ⟨more a₁,more b₁,more x₁,more y₁⟩,z⟩
  have sw : Tickets.Small (aleph m) w :=  (site.domain _).mp inW
  obtain ⟨t,st,r⟩ := Tickets.traceOf (aleph0_le_aleph m) l w sw
  exact ⟨⟨w,sw⟩,⟨t,st⟩,r,member,(getEval ..).mpr cert⟩


end Singular.Wide.BooleanOrders
end
