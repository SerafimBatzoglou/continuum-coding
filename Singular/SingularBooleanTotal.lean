import SingularBooleanGraph
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.BooleanOrders
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
open FiniteHeight.Transfinite
open SingularProduct.Moving (Stage Scale Wiring Columns select Sep Result)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z U : Obj P} {A B C : Z} {δ : Ordinal.{0}}

open BooleanTest.Game
open FiniteHeight.Template.Boolean (truth_sub small_mono read_vec give_vec)
open ForcedOrders (chooseM emptyN)
variable {R : Type} [Preorder R] {S : Scale (aleph δ)}
    {T : SingularProduct.Moving.Table (aleph δ)} {σ : Wiring (aleph δ) R (Columns (aleph δ))}
    [Nonempty (Stage S T σ)]

open ForcedOrders (six)
open Absolute (getM outputs graph evalTotal)
theorem ok (c : Literal (Tickets.zone S) S T σ)
    (p : Stage S T σ) :
    (truth valid (slots (topSet (Stage S T σ) δ) (name _ (site (aleph δ)))
      (Tickets.bookName S T σ) (Tickets.bookName S T σ))).atCond p := by
  let v := slots (Zone.domain (aleph δ) (Stage S T σ)) (name (Stage S T σ) (site (aleph δ))) (Tickets.bookName S T σ) (Tickets.bookName S T σ)
  have h := ((c _).2 _ Slot.k Slot.b Slot.x v rfl rfl p).mpr (eq_refl _ _)
  apply truth_subst _ h
  intro slot
  cases slot
  · exact eq_trans (Zone.domainEq _) (nameOrd _ _)
  · exact eq_refl _ _
  · exact eq_refl _ _
  · exact eq_refl _ _

theorem markTop {t : Z} (h : Read.run Shared.marker ∅ (aleph δ).ord.toZFSet (site (aleph δ)) t) (p : P) :
    (truth Shared.marker (slots (name P ∅) (topSet P δ) (name P (site (aleph δ)))
      (name P t))).atCond p := by
  apply truth_subst _ (Tickets.markerAt h p)
  intro slot
  cases slot
  · exact eq_refl _ _
  · exact eq_trans (Zone.domainEq _) (nameOrd _ _)
  · exact eq_refl _ _
  · exact eq_refl _ _

theorem tagTop (i : Positions δ) {w : Z} (h : Read.run getM (aleph δ).ord.toZFSet (adr i) (item i) w)
    (p : P) : (truth getM (slots (topSet P δ) (atOrd P δ i).val
      (name P (item i)) (name P w))).atCond p := by
  have t : (truth getM (slots (name P (aleph δ).ord.toZFSet) (name P (adr i))
      (name P (item i)) (name P w))).atCond p := by rw [groundTest]; exact h
  apply truth_subst _ t
  intro slot
  cases slot
  · exact nameOrd (aleph δ).ord p
  · exact nameOrd i.toOrd.val p
  · exact eq_refl _ _
  · exact eq_refl _ _

def checkName (P : Type) [Preorder P] [Nonempty P] (x : Z)
    (h : Height.At (Order.succ (aleph δ)) x) : Candidates (aleph δ) P :=
  ⟨name P x,packed (aleph0_le_aleph _) h⟩

theorem complete (l : Singular.LocalGround (aleph δ)) (c : Literal (Tickets.zone S) S T σ)
    (full : Bool) (i : Positions δ) (x : Obj (Stage S T σ)) (p : Stage S T σ)
    (h : (row (S := S) (T := T) (σ := σ) full i x).atCond p) :
    ∃ w : Candidates (aleph δ) (Stage S T σ), (checksRow δ (formula full) (atOrd _ δ i).val x w.val).atCond p := by
  obtain ⟨t,st,mt⟩ := Tickets.mark (aleph0_le_aleph δ)
  obtain ⟨w,f,r,m,n⟩ := localProgram l i
  have sm := smallItem i
  obtain ⟨U,tr,k,y⟩ := sm
  have sU := (Height.at_succ S.infκ _).mpr (Height.inside tr (Order.lt_succ_iff.mp k) U (fun _ j => j))
  obtain ⟨sd,sf⟩ := graphPacked S.infκ (Tickets.bookName S T σ) sU
  have inf : ℵ₀ ≤ (aleph δ) := aleph0_le_aleph _
  have cap : Height.At (Order.succ (aleph δ)) (aleph δ).ord.toZFSet := (Param.point S.infκ).property
  have siteSmall : Height.At (Order.succ (aleph δ)) (site (aleph δ)) :=
    smallStage inf (smallEmpty inf) cap (ZFSet.isOrdinal_toZFSet _)
  let N := checkName (δ := δ) (Stage S T σ)
  let D := outputs (Tickets.bookName S T σ) U
  let F := graph (Tickets.bookName S T σ) U
  let t' : Fin 11 → Candidates (aleph δ) (Stage S T σ) := ![N ∅ (smallEmpty inf),
    N _ siteSmall,N t st,⟨Tickets.bookName S T σ,(c _).1⟩,
    N w.val (w.property),N f.val (f.property),
    N _ (smallItem i),⟨output (S := S) (T := T) (σ := σ) i,valPacked S.infκ _ _ (smallItem i)⟩,
    N U (sU),⟨D,sd⟩,⟨F,sf⟩]
  let vec := Subtype.val ∘ t'
  let bag := family vec
  have packedBag : Packed (aleph δ) bag := Packed.of_family inf vec (mk_lt_aleph0.le.trans inf)
    (fun j => (t' j).property)
  refine ⟨⟨bag,packedBag⟩,?_⟩
  apply give_vec (f := body full) vec id rfl
  apply (check_iff ..).mpr
  refine ⟨markTop mt p,ok c p,?_,inside m p,tagTop i n p,?_,h⟩
  · change (truth Recipe.origin (slots (name _ ∅) (name _ w.val) (name _ w.val)
      (name _ f.val))).atCond p
    rw [groundTest]
    exact r
  · let v := six (Tickets.bookName S T σ) (name (Stage S T σ) (item i)) (output (S := S) (T := T) (σ := σ) i) (name _ U) D F
    exact evalTotal 0 1 2 3 4 5 v tr rfl rfl rfl rfl y rfl p

theorem certified (l : Singular.LocalGround (aleph δ)) (c : Literal (Tickets.zone S) S T σ)
    (full : Bool) (p : Stage S T σ) : Certified p (row (S := S) (T := T) (σ := σ) full) (formula full) := by
  refine ⟨fun i x w q _ h => sound c full i x w q h,?_⟩
  intro i x q _ h r k
  have small : Packed (aleph δ) (output (S := S) (T := T) (σ := σ) i) := valPacked S.infκ _ _ (smallItem _)
  obtain ⟨s,d,y,g⟩ := provide full small r
  obtain ⟨w,t⟩ := complete l c full i y.val s g
  exact ⟨s,d,y,w,same (Value.down _ (d.trans k) h) g,t⟩


end Singular.Wide.BooleanOrders
end
