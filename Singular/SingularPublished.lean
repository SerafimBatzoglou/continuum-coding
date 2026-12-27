import SingularGroundGCH
/-! Scope of the single-tree input. The published derived trees have
synchronized tuples and distinct roots at one level. -/
noncomputable section
namespace SingularProduct
open Continuum LevelTree Cardinal Set Ordinal
variable {ρ θ : Cardinal.{0}} {L : LevelTree ρ}

def Derived (θ : Cardinal.{0}) {ρ : Cardinal.{0}} (L : LevelTree ρ) :=
  ∀ {A : Type}, Nonempty A → #A < θ → ∀ r : A → L.Node, Function.Injective r →
    (∀ i j, (r i).height = (r j).height) →
    ∀ x : Index ρ → A → L.Node, (∀ i a, x i a ≤ r a) →
      (∀ i a b, (x i a).height = (x i b).height) →
        ∃ i j, i ≠ j ∧ ((∀ a, x i a ≤ x j a) ∨ ∀ a, x j a ≤ x i a)

def ChainComplete (θ : Cardinal.{0}) {ρ : Cardinal.{0}} (L : LevelTree ρ) :=
  ∀ S : Set L.Node, #S < θ → (∀ x ∈ S, ∀ y ∈ S, x ≤ y ∨ y ≤ x) →
    ∃ z, ∀ x ∈ S, z ≤ x

theorem directedComplete (c : ChainComplete θ L) : NodeClosed θ L := by
  intro I f s d
  have line : ∀ x ∈ Set.range f, ∀ y ∈ Set.range f, x ≤ y ∨ y ≤ x := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    obtain ⟨k,a,b⟩ := d i j
    exact Node.comparable ⟨_,a,b⟩
  obtain ⟨z,h⟩ := c _ (mk_range_le.trans_lt s) line
  exact ⟨z,fun j => h _ ⟨j,rfl⟩⟩

theorem fromDerived (reg : RegularHeight ρ) (le : θ ≤ ρ) (normal : L.Normal)
    (d : Derived θ L) : Free θ L := by
  intro A sz r inj eq I big x below
  obtain ⟨e⟩ := (le_def _ _).mp ((mk_ord_toType ρ).le.trans big)
  by_cases ne : Nonempty A
  · have extend (i : Index ρ) : ∃ f : A → L.Node, (∀ a, f a ≤ x (e i) a) ∧
        ∀ a b, (f a).height = (f b).height := by
      obtain ⟨γ,h⟩ := reg.strict_bound (sz.trans_le le) (fun a => (x (e i) a).height)
      choose f l k using fun a => normal _ _ (h a)
      exact ⟨f,l,fun a b => (k a).trans (k b).symm⟩
    choose y l h using extend
    obtain ⟨i,j,neq,c⟩ := d ne sz r inj eq y (fun i a => (l _ _).trans (below _ _)) h
    refine ⟨_,_,e.injective.ne neq,fun a => ?_⟩
    exact c.elim (fun k => ⟨_,l i a,(k a).trans (l j a)⟩)
      (fun k => ⟨_,(k a).trans (l i a),l j a⟩)
  · obtain ⟨i⟩ := Index.nonempty reg.unct.le
    let _ := reg.no_max
    obtain ⟨j,h⟩ := exists_gt i
    exact ⟨_,_,e.injective.ne h.ne,fun a => (ne ⟨a⟩).elim⟩

theorem broad (lt : θ < ρ) (norm : L.Normal) (split : L.Splitting) :
    ∃ a, θ ≤ #(L.level a) := by
  let a : Index ρ := Index.ofOrd θ.ord (ord_lt_ord.mpr lt)
  obtain ⟨v,m⟩ := L.onto a
  let z : L.Node := ⟨v,a,m⟩
  have fork (i : Iio a) : ∃ w y x : L.Node, w.height = i.val ∧ z ≤ w ∧
      x.height = a ∧ x ≤ y ∧ y ≤ w ∧ Incompatible y z ∧
      ∀ k, i.val < k → y.height ≤ k := by
    obtain ⟨w,h,e⟩ := z.project (show i.val ≤ z.height from i.property.le)
    obtain ⟨p,q,l,b,d,_,j,f⟩ := split w
    have sep : Incompatible p z ∨ Incompatible q z := by
      by_contra! bad
      obtain ⟨c,t⟩ := bad
      have cp : Compatible p z := not_not.mp c
      have cq : Compatible q z := not_not.mp t
      have through (x : L.Node) (s : Compatible x z) (k : x.height ≤ z.height) : z ≤ x := by
        rcases k.eq_or_lt with e|e
        · exact (Node.same s e).ge
        · exact Or.inr (Node.pred_of_lt s e)
      exact d (Node.same ⟨z,through p cp (f _ (h ▸ i.property)),
        through q cq (j ▸ f _ (h ▸ i.property))⟩ j)
    have branch (y : L.Node)
        (eq : y.height = p.height) : ∃ x : L.Node, x.height = a ∧ x ≤ y := by
      have t := f a (by rw [h]; exact i.property)
      rcases (eq.le.trans t).eq_or_lt with u|u
      · exact ⟨y,u,le_rfl⟩
      obtain ⟨x,m,s⟩ := norm y a u
      exact ⟨x,s,m⟩
    rcases sep with s|s
    · obtain ⟨x,t,u⟩ := branch p rfl
      exact ⟨w,p,x,h,e,t,u,l,s,fun k a => f _ (h ▸ a)⟩
    obtain ⟨x,t,u⟩ := branch q j.symm
    exact ⟨w,q,x,h,e,t,u,b,s,fun k a => j.ge.trans (f _ (h ▸ a))⟩
  choose w y x k l b u v' bad bound using fork
  let g (i : Iio a) : L.level a := ⟨(x i).val,by rw [← b i]; exact (x i).mem⟩
  have sep (i j : Iio a) (h : i < j) : g i ≠ g j := by
    intro t
    have e : x i = x j := Node.ext (congrArg Subtype.val t)
    have c : Compatible (y i) (w j) := ⟨x i,u i,e.le.trans ((u j).trans (v' j))⟩
    have ht : (y i).height ≤ (w j).height := (bound i _ h).trans_eq (k j).symm
    have r : w j ≤ y i := ht.eq_or_lt.elim (fun a => (Node.same c a).ge)
      fun a => Or.inr (Node.pred_of_lt c a)
    exact bad i ⟨_,(l j).trans r,le_rfl⟩
  have ig : Function.Injective g := by
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => sep j i h e.symm)
      (le_of_not_gt fun h => sep i j h e)
  refine ⟨a,?_⟩
  have d := mk_le_of_injective ig
  rwa [← Index.rank_card,show Index.rank a = θ.ord from Index.rank_ofOrd _,card_ord] at d

def Published := ∀ n, ∃ L : LevelTree (ht n),
  L.Normal ∧ L.Splitting ∧ ChainComplete (width n) L ∧ Derived (width n) L ∧
    ∀ i, #(L.level i) ≤ width n

theorem external (p : Published) : FreeInput := by
  intro n
  obtain ⟨T,l,s,c,g,b⟩ := p n
  have lt : width n < ht n := FiniteHeight.strict (Nat.lt_succ_self _)
  exact ⟨T,l,s,directedComplete c,fromDerived (htReg n) lt.le l g,b,broad lt l s⟩

end SingularProduct
end
