import SingularForcedGraph
noncomputable section
open scoped Flypitch bSet
namespace Singular.ForcedOrders
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
open FiniteHeight.Transfinite Absolute SingularProduct BooleanTest.Game
open FiniteHeight.Template.Boolean (truth_sub small_mono read_vec give_vec)
open Ordinal
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z : Obj P} {T : Trees} [Nonempty (Visible T)]

theorem ok (c : Read.Catalogue Rows.queries T) (pr : Properties T)
    (p : Visible T) :
    (truth Absolute.valid (slots (topSet (Visible T) ω) (name _ (site K))
      (record T) (record T))).atCond p := by
  let v := slots (BoolSet.domain (Visible T)) (name (Visible T) (site K)) (record T) (record T)
  have h := (literal c pr.2.2.2.2.2 Slot.k Slot.b Slot.x v rfl rfl p).mpr (eq_refl _ _)
  apply truth_subst _ h
  intro slot
  cases slot
  · exact eq_trans (domainEq _) (nameOrd _ _)
  · exact eq_refl _ _
  · exact eq_refl _ _
  · exact eq_refl _ _

theorem markTop {t : Z} (h : Read.run Shared.marker ∅ top.val (site K) t) (p : P) :
    (truth Shared.marker (slots (name P ∅) (topSet P ω) (name P (site K))
      (name P t))).atCond p := by
  apply truth_subst _ (markerAt h p)
  intro slot
  cases slot
  · exact eq_refl _ _
  · exact eq_trans (domainEq _) (nameOrd _ _)
  · exact eq_refl _ _
  · exact eq_refl _ _

theorem tagTop (i : Position) {w : Z} (h : Read.run getM top.val (adr i) (item i) w)
    (p : P) : (truth getM (slots (topSet P ω) (atOrd P ω i).val
      (name P (item i)) (name P w))).atCond p := by
  have t : (truth getM (slots (name P top.val) (name P (adr i))
      (name P (item i)) (name P w))).atCond p := by rw [groundTest]; exact h
  apply truth_subst _ t
  intro slot
  cases slot
  · exact nameOrd K.ord p
  · exact nameOrd i.toOrd.val p
  · exact eq_refl _ _
  · exact eq_refl _ _

def checkName (P : Type) [Preorder P] [Nonempty P] (x : Z)
    (h : Height.At (Order.succ K) x) : Candidates K P :=
  ⟨name P x,packed (aleph0_le_aleph _) h⟩

theorem complete (l : Recipe.GroundL) (c : Read.Catalogue Rows.queries T) (pr : Properties T)
    (full : Bool) (i : Position) (x : Obj (Visible T)) (p : Visible T)
    (h : (row T full i x).atCond p) :
    ∃ w : Candidates K (Visible T), (checksRow ω (formula full) (atOrd _ ω i).val x w.val).atCond p := by
  obtain ⟨t,st,mt⟩ := mark
  obtain ⟨w,f,r,m,n⟩ := localProgram l i
  have sm := smallItem i
  rw [height] at sm
  obtain ⟨U,tr,k,y⟩ := sm
  have sU := Height.inside tr (Order.lt_succ_iff.mp k) U (by exact fun _ j => j)
  obtain ⟨sd,sf⟩ := graphPacked (record T) sU
  have inf : ℵ₀ ≤ K := aleph0_le_aleph _
  have cap : Height.At (Order.succ K) top.val := by rw [← height]; exact top.property
  have siteSmall : Height.At (Order.succ K) (site K) :=
    smallStage inf (smallEmpty inf) cap (ZFSet.isOrdinal_toZFSet _)
  let N := checkName (Visible T)
  let D := outputs (record T) U
  let F := graph (record T) U
  let t' : Fin 11 → Candidates K (Visible T) := ![N ∅ (smallEmpty inf),
    N _ siteSmall,N t st,⟨record T,recordPacked ..⟩,
    N w.val (by rw [← height]; exact w.property),N f.val (by rw [← height]; exact f.property),
    N _ (by rw [← height]; exact smallItem i),⟨output T i,valPacked _ _ (smallItem i)⟩,
    N U (by rw [← height]; exact sU),⟨D,sd⟩,⟨F,sf⟩]
  let vec := Subtype.val ∘ t'
  let bag := family vec
  have packedBag : Packed K bag := Packed.of_family inf vec (mk_lt_aleph0.le.trans inf)
    (fun j => (t' j).property)
  refine ⟨⟨bag,packedBag⟩,?_⟩
  apply give_vec (f := body full) vec id rfl
  apply (check_iff ..).mpr
  refine ⟨markTop mt p,ok c pr p,?_,inside m p,tagTop i n p,?_,h⟩
  · change (truth Recipe.origin (slots (name _ ∅) (name _ w.val) (name _ w.val)
      (name _ f.val))).atCond p
    rw [groundTest]
    exact r
  · let v := six (record T) (name (Visible T) (item i)) (output T i) (name _ U) D F
    exact evalTotal 0 1 2 3 4 5 v tr rfl rfl rfl rfl y rfl p

theorem certified (l : Recipe.GroundL) (c : Read.Catalogue Rows.queries T) (pr : Properties T)
    (full : Bool) (p : Visible T) : Certified p (row T full) (formula full) := by
  refine ⟨fun i x w q _ h => sound c pr full i x w q h,?_⟩
  intro i x q _ h r k
  have small : Packed K (output T i) := valPacked _ _ (smallItem _)
  obtain ⟨s,d,y,g⟩ := provide full small r
  obtain ⟨w,t⟩ := complete l c pr full i y.val s g
  exact ⟨s,d,y,w,same (Value.down _ (d.trans k) h) g,t⟩

end Singular.ForcedOrders
end
