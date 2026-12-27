import SingularBooleanTotal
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
def space (δ : Ordinal.{0}) (full : Bool) (x : Obj P) :=
  if full then x ∈ᴮ SmallName.domain (aleph δ) P else powerDomain δ x

theorem scope (cap : Collects (aleph δ) P) (p : P) (full : Bool) :
    InScope p δ (space δ full) full := by
  intro x y q _ hx hy
  cases full
  · rfl
  rw [domainEqH cap] at hx hy
  exact ⟨fun _ => ⟨hx,hy⟩,fun _ => trivial⟩

theorem subsetSmall (cap : Collects (aleph δ) P) (h : (powerDomain δ x).atCond p) :
    (x ∈ᴮ SmallName.domain (aleph δ) P).atCond p := by
  let a := SmallName.Coordinates.ord P (aleph δ).ord
  have inf : ℵ₀ ≤ (aleph δ) := aleph0_le_aleph _
  have packed : Packed (aleph δ) (a.write (a.trace x)) :=
    a.packed_write inf (mk_ord_toType _).le (fun i => Packed.ground_packed inf _
      ((Ordinal.card_le_card i.toOrd.property.le).trans_eq (card_ord _))) _
  have g : (x ⊆ᴮ family a.point).atCond p := by
    change (x ⊆ᴮ ground P (aleph δ).ord).atCond p at h
    rw [ground_eq] at h
    exact h
  have eq := a.reconstruct (a.trace x) g (fun _ _ _ => Iff.rfl)
  exact mem_subst (eq_flip eq) (eq_refl _ _) (packed.in_domain inf cap le_rfl p)

theorem smallSpace (cap : Collects (aleph δ) P) (full : Bool) (h : (space δ full x).atCond p) :
    (x ∈ᴮ SmallName.domain (aleph δ) P).atCond p := by
  cases full
  · exact subsetSmall cap h
  · exact h

theorem contains (cap : Collects (aleph δ) P) (full : Bool) (h : (powerDomain δ x).atCond p) :
    (space δ full x).atCond p := by
  cases full
  · exact h
  · exact subsetSmall cap h

theorem large (cap : Collects (aleph δ) P) (full : Bool) (p : P) :
    ∃ f : Positions δ → Obj P, (∀ i, (space δ full (f i)).atCond p) ∧
      ∀ i j q, q ≤ p → (f i =ᴮ f j).atCond q → i = j := by
  have l : #(Positions δ) ≤ #(Height.Idx (aleph δ).ord.toZFSet.powerset) := by
    change #(aleph (δ+1) : Cardinal.{0}).ord.ToType ≤ (aleph δ).ord.toZFSet.powerset.card
    rw [mk_ord_toType,ZFSet.card_powerset,Ordering.topCard,← succ_aleph]
    exact Order.succ_le_iff.mpr (cantor (aleph δ))
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp l
  let s := fun i => (Height.enum (aleph δ).ord.toZFSet.powerset (e i)).val
  refine ⟨fun i => name P (s i),fun i => contains cap full ?_,fun i j q _ eq =>
    e.injective ((Height.enum _).injective (Subtype.ext (BoolSet.inj eq)))⟩
  have sub : s i ⊆ (aleph δ).ord.toZFSet := ZFSet.mem_powerset.mp (Height.enum _ _).property
  rw [powerDomain,bSet.subset_unfold',all_at]
  intro y
  apply (imp_at ..).mpr
  intro q _ m
  apply Value.regular
  intro r k
  obtain ⟨u,b,z,g,f⟩ := (name_mem ..).mp m r k
  exact ⟨u,b,mem_subst (eq_flip f) (nameOrd (aleph δ).ord _) (inside (sub g) _)⟩

theorem hit (l : Singular.LocalGround (aleph δ)) (pr : Param.Ready S T σ)
    {p : Stage S T σ} {x : Obj (Stage S T σ)} (full : Bool) (h : (space δ full x).atCond p) :
    (⨆ i, row (S := S) (T := T) (σ := σ) full i x).atCond p := by
  have m := smallSpace (Fresh.capacity pr.order pr.small) full h
  apply (some_at ..).mpr
  intro q k
  obtain ⟨r,d,z,e⟩ := (family_mem ..).mp m q k
  obtain ⟨i,t⟩ := ontoItem l _ (Tickets.translated z.name)
  have eq : (x =ᴮ output (S := S) (T := T) (σ := σ) i).atCond r := by
    rw [output,t]
    exact eq_trans e (translatedEq pr.sep z.name r)
  refine ⟨r,d,i,?_⟩
  cases full
  · exact (whenIn (powerChange (Value.down _ (d.trans k) h) eq)).mpr eq
  · exact eq

theorem list (l : Singular.LocalGround (aleph δ)) (pr : Param.Ready S T σ) (full : Bool) (p : Stage S T σ) :
    ListAt p (space δ full) (row (S := S) (T := T) (σ := σ) full) := by
  have inf : ℵ₀ ≤ (aleph δ) := aleph0_le_aleph _
  have small (i : Positions δ) : Packed (aleph δ) (output (S := S) (T := T) (σ := σ) i) := valPacked S.infκ _ _ (smallItem _)
  refine ⟨fun _ _ _ _ _ h e => changeOutput h e,fun _ _ _ _ _ h e => same h e,?_,?_,
    fun _ _ _ => hit l pr full,large (Fresh.capacity pr.order pr.small) full p⟩
  · intro i x q _ h
    cases full
    · exact powerValid h
    · exact mem_subst (eq_flip h) (eq_refl _ _)
        ((small i).in_domain inf (Fresh.capacity pr.order pr.small) le_rfl q)
  · intro i
    apply (some_at ..).mpr
    intro q _
    obtain ⟨r,d,y,h⟩ := provide full (small i) q
    exact ⟨r,d,y.val,h⟩

theorem good (l : Singular.LocalGround (aleph δ)) (pr : Param.Ready S T σ)
    (full : Bool) (p : Stage S T σ) :
    GoodAt p (space δ full) (row (S := S) (T := T) (σ := σ) full) full (formula full) :=
  (list l pr full p).goodLocal (certified l pr.reads full p) (Fresh.capacity pr.order pr.small)
    (scope (Fresh.capacity pr.order pr.small) p full)


end Singular.Wide.BooleanOrders
end
