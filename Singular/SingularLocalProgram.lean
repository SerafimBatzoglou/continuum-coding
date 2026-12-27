import SingularOrdinalGood
/-! A checked small ground witness for each entry of the constructible list. -/
noncomputable section
open scoped Flypitch bSet
namespace Singular.Absolute
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z U : Obj P} {A B C : Z}

open Ranks Syntax FiniteHeight.Transfinite
abbrev Position := Positions Ordinal.omega0

def adr (i : Position) := i.toOrd.val.toZFSet
theorem bound (i : Position) : i.toOrd.val < Orders.μ.ord := by
  rw [Orders.μ,K,succ_aleph]
  exact i.toOrd.property

def ptr (i : Position) := Continuum.Index.ofOrd _ (bound i)
def item (i : Position) := listing Orders.big.le (ptr i)

theorem point (i : Position) : pt (ptr i) = adr i := by simp [pt,ptr,adr]

theorem onto : Function.Surjective ptr := by
  intro j
  let u := Continuum.Index.rank j
  have l : u < (aleph (Ordinal.omega0 + 1) : Cardinal.{0}).ord := by
    rw [← succ_aleph]
    exact Continuum.Index.rank_lt j
  let i : Position := Ordinal.ToType.mk ⟨u,l⟩
  refine ⟨i,Continuum.Index.rank_inj ?_⟩
  simp only [ptr,Continuum.Index.rank_ofOrd,i,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply]
  rfl

theorem listedAt (i : Position) (r : Z) :
    (∃ w, Orders.Gets top.val (adr i) r w) ↔ item i = r := by
  rw [Orders.gets,← point]
  simp only [pt_inj.eq_iff,exists_eq_left,item]

theorem smallItem (i : Position) : Inside (item i) := by
  rw [height]
  exact ((site_eq Orders.big).mp (listing_mem Orders.big.le (ptr i))).2

theorem smallAdr (i : Position) : Inside (adr i) := by
  rw [height]
  exact smallOrd (aleph0_le_aleph _) (ZFSet.isOrdinal_toZFSet _)
    (Order.lt_succ_iff.mp ((ordMem (ZFSet.isOrdinal_toZFSet _)).mp
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr (bound i))))

theorem ontoItem (l : Recipe.GroundL) (r : Z) (m : Inside r) : ∃ i, item i = r := by
  obtain ⟨j,g⟩ := (Ranks.list_iff Orders.big.le r).mpr ((site_eq Orders.big).mpr
    ⟨l r m,by rw [← height]; exact m⟩)
  obtain ⟨i,rfl⟩ := onto j
  exact ⟨i,g⟩

theorem getSyntax :
    ∃ F : Language.Matrix Slot, ∀ w, F.eval belongs w ↔
      Orders.Gets (w .k) (w .b) (w .x) (w .w) :=
  liftToMatrix (Orders.synGets (Syntax.first _) (Syntax.first _) (Syntax.first _) (Syntax.first _))

def getM := getSyntax.choose
theorem getEval (k i r w : Z) :
    Read.run getM k i r w ↔ Orders.Gets k i r w :=
  getSyntax.choose_spec (slots k i r w)

theorem localProgram (l : Recipe.GroundL) (i : Position) :
    ∃ w : V, ∃ t : V, Read.run Recipe.origin ∅ w.val w.val t.val ∧
      item i ∈ w.val ∧ Read.run getM top.val (adr i) (item i) w.val := by
  let μ := Orders.μ
  have site : Local μ (Godel.site μ) := by
    refine ⟨Orders.big,fun x => (site_eq Orders.big).trans ⟨And.right,fun m => ⟨l x ?_,m⟩⟩⟩
    rw [height]
    exact m
  classical
  let _ : Fintype FiniteHeight.Entry := ⟨{.k,.b,.x},by intro j; cases j <;> simp⟩
  let u := FiniteHeight.entry top.val (adr i) (item i)
  have syn : Built (base (FiniteHeight.Entry ⊕ Unit)) (fun w =>
        w (.inl .x) ∈ w (.inr ()) ∧
        Orders.Gets (w (.inl .k)) (w (.inl .b)) (w (.inl .x)) (w (.inr ()))) :=
      both (relMem (Syntax.first _) (Syntax.first _)) (Orders.synGets
        (Syntax.first _) (Syntax.first _) (Syntax.first _) (Syntax.first _))
  have small (slot : FiniteHeight.Entry) : u slot ∈ Godel.site μ := by
    apply (site.domain _).mpr
    change Height.At (Order.succ K) _
    rw [← height]
    cases slot
    · exact top.property
    · exact smallAdr i
    · exact smallItem i
  obtain ⟨W,δ,m,g,⟨f,n,h⟩,e,j,H,q,F,b,G,⟨a₁,b₁,x₁,y₁⟩,z⟩ := (listedAt i _).mpr rfl
  have more {x : Z} (k : x ∈ W) : x ∈ insert (item i) W := ZFSet.mem_insert_iff.mpr (.inr k)
  obtain ⟨w,inW,member,cert⟩ := site.shrink u small syn (insert (item i) W)
    ⟨ZFSet.mem_insert_iff.mpr (.inl rfl),δ,more m,g,⟨f,more n,h⟩,e,more j,H,more q,F,more b,G,
      ⟨more a₁,more b₁,more x₁,more y₁⟩,z⟩
  have sw : Inside w := by rw [height]; exact (site.domain _).mp inW
  obtain ⟨t,st,r⟩ := Recipe.traceOf l w sw
  exact ⟨⟨w,sw⟩,⟨t,st⟩,r,member,(getEval ..).mpr cert⟩

end Singular.Absolute
end
