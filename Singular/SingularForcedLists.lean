import SingularForcedTotal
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

def space (full : Bool) (x : Obj P) :=
  if full then x ∈ᴮ SmallName.domain K P else powerDomain ω x

theorem scope (cap : Collects K P) (p : P) (full : Bool) :
    InScope p ω (space full) full := by
  intro x y q _ hx hy
  cases full
  · rfl
  rw [domainEqH cap] at hx hy
  exact ⟨fun _ => ⟨hx,hy⟩,fun _ => trivial⟩

theorem subsetSmall (cap : Collects K P) (h : (powerDomain ω x).atCond p) :
    (x ∈ᴮ SmallName.domain K P).atCond p := by
  let a := Coordinates.ord P K.ord
  have inf : ℵ₀ ≤ K := aleph0_le_aleph _
  have packed : Packed K (a.write (a.trace x)) :=
    a.packed_write inf (mk_ord_toType _).le (fun i => Packed.ground_packed inf _
      ((Ordinal.card_le_card i.toOrd.property.le).trans_eq (card_ord _))) _
  have g : (x ⊆ᴮ family a.point).atCond p := by
    change (x ⊆ᴮ ground P K.ord).atCond p at h
    rw [ground_eq] at h
    exact h
  have eq := a.reconstruct (a.trace x) g (fun _ _ _ => Iff.rfl)
  exact mem_subst (eq_flip eq) (eq_refl _ _) (packed.in_domain inf cap le_rfl p)

theorem smallSpace (cap : Collects K P) (full : Bool) (h : (space full x).atCond p) :
    (x ∈ᴮ SmallName.domain K P).atCond p := by
  cases full
  · exact subsetSmall cap h
  · exact h

theorem contains (cap : Collects K P) (full : Bool) (h : (powerDomain ω x).atCond p) :
    (space full x).atCond p := by
  cases full
  · exact h
  · exact subsetSmall cap h

theorem large (cap : Collects K P) (full : Bool) (p : P) :
    ∃ f : Position → Obj P, (∀ i, (space full (f i)).atCond p) ∧
      ∀ i j q, q ≤ p → (f i =ᴮ f j).atCond q → i = j := by
  have l : #Position ≤ #(Height.Idx top.val.powerset) := by
    change #(aleph (ω+1) : Cardinal.{0}).ord.ToType ≤ top.val.powerset.card
    rw [mk_ord_toType,ZFSet.card_powerset,top_card,← succ_aleph]
    exact Order.succ_le_iff.mpr (cantor K)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp l
  let s := fun i => (Height.enum top.val.powerset (e i)).val
  refine ⟨fun i => name P (s i),fun i => contains cap full ?_,fun i j q _ eq =>
    e.injective ((Height.enum _).injective (Subtype.ext (BoolSet.inj eq)))⟩
  have sub : s i ⊆ top.val := ZFSet.mem_powerset.mp (Height.enum _ _).property
  rw [powerDomain,bSet.subset_unfold',all_at]
  intro y
  apply (imp_at ..).mpr
  intro q _ m
  apply Value.regular
  intro r k
  obtain ⟨u,b,z,g,f⟩ := (name_mem ..).mp m r k
  exact ⟨u,b,mem_subst (eq_flip f) (nameOrd K.ord _) (inside (sub g) _)⟩

theorem hit (l : Recipe.GroundL) (pr : Properties T)
    {p : Visible T} {x : Obj (Visible T)} (full : Bool) (h : (space full x).atCond p) :
    (⨆ i, row T full i x).atCond p := by
  have m := smallSpace (collectVisible pr) full h
  apply (some_at ..).mpr
  intro q k
  obtain ⟨r,d,z,e⟩ := (family_mem ..).mp m q k
  obtain ⟨i,t⟩ := ontoItem l _ (Recipe.translated z.name)
  have eq : (x =ᴮ output T i).atCond r := by
    rw [output,t]
    exact eq_trans e (translatedEq z.name r)
  refine ⟨r,d,i,?_⟩
  cases full
  · exact (whenIn (powerChange (Value.down _ (d.trans k) h) eq)).mpr eq
  · exact eq

theorem list (l : Recipe.GroundL) (pr : Properties T) (full : Bool) (p : Visible T) :
    ListAt p (space full) (row T full) := by
  have inf : ℵ₀ ≤ K := aleph0_le_aleph _
  have small (i : Position) : Packed K (output T i) := valPacked _ _ (smallItem _)
  refine ⟨fun _ _ _ _ _ h e => changeOutput h e,fun _ _ _ _ _ h e => same h e,?_,?_,
    fun _ _ _ => hit l pr full,large (collectVisible pr) full p⟩
  · intro i x q _ h
    cases full
    · exact powerValid h
    · exact mem_subst (eq_flip h) (eq_refl _ _)
        ((small i).in_domain inf (collectVisible pr) le_rfl q)
  · intro i
    apply (some_at ..).mpr
    intro q _
    obtain ⟨r,d,y,h⟩ := provide full (small i) q
    exact ⟨r,d,y.val,h⟩

theorem good (l : Recipe.GroundL) (c : Read.Catalogue Rows.queries T) (pr : Properties T)
    (full : Bool) (p : Visible T) :
    GoodAt p (space full) (row T full) full (formula full) :=
  (list l pr full p).good (certified l c pr full p) (levelsVisible pr) (collectVisible pr)
    (scope (collectVisible pr) p full)

end Singular.ForcedOrders
end
