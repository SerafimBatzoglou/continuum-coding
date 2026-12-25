import Continuum.Preselection

/-! # The branch forcing for a named selection of named trees -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing
variable {β θ ρ κ μ : Cardinal.{0}} {P R I : Type} [Preorder P] [Preorder R]
    {A : Arithmetic θ ρ} {Z : I → Stem ρ → Value P}
    {π : Projection R P} {C : I → Value R}

/-- The support and stems are decided by the first coordinate. The set
of permitted indices and both families of approximations may vary. -/
@[ext] structure PickOrder (θ : Cardinal.{0}) (π : Projection R P)
    (Z : I → Stem ρ → Value P) (C : I → Value R) where
  first : R
  supp : Set I
  small : #supp < θ
  node : supp → Stem ρ
  active : ∀ i : supp, (C i.val).atCond first
  valid : ∀ i : supp, (Z i.val (node i)).atCond (π.proj first)

namespace PickOrder

instance : Preorder (PickOrder θ π Z C) where
  le x y := x.first ≤ y.first ∧ ∀ i (h : i ∈ y.supp),
    ∃ k : i ∈ x.supp, x.node ⟨i,k⟩ ≤ y.node ⟨i,h⟩
  le_refl _ := ⟨le_rfl,fun _ h => ⟨h,le_rfl⟩⟩
  le_trans x y z a b := by
    refine ⟨a.1.trans b.1,fun i h => ?_⟩
    obtain ⟨m,k⟩ := b.2 i h
    obtain ⟨n,l⟩ := a.2 i m
    exact ⟨n,l.trans k⟩

def move (x : PickOrder θ π Z C) (y : R) (l : y ≤ x.first) : PickOrder θ π Z C :=
  ⟨y,x.supp,x.small,x.node,fun i => Value.down _ l (x.active i),
    fun i => Value.down _ (π.mono l) (x.valid i)⟩

theorem move_le (x : PickOrder θ π Z C) (y : R) (l : y ≤ x.first) : x.move y l ≤ x :=
  ⟨l,fun _ h => ⟨h,le_rfl⟩⟩

def previous : Projection (PickOrder θ π Z C) R where
  proj := first
  mono _ _ h := h.1
  lift x y l := ⟨x.move y l,x.move_le y l,le_rfl⟩

def prior : Projection (PickOrder θ π Z C) P where
  proj x := π.proj x.first
  mono _ _ h := π.mono h.1
  lift x p l := by
    obtain ⟨y,k,g⟩ := π.lift x.first p l
    exact ⟨x.move y k,x.move_le y k,g⟩

def empty (reg : RegularHeight θ) (r : R) : PickOrder θ π Z C where
  first := r
  supp := ∅
  small := by simpa using (aleph0_pos.trans reg.unct)
  node i := False.elim i.property
  active i := False.elim i.property
  valid i := False.elim i.property

def graph (x : PickOrder θ π Z C) : Set (I × Stem ρ) :=
  range (fun i : x.supp => (i.val,x.node i))

theorem size (A : Arithmetic θ ρ) (le : ρ ≤ κ) (eq : _root_.Order.succ κ = μ)
    (pow : μ ^ κ = μ) (sm : #R ≤ μ) (many : #I ≤ μ) :
    #(PickOrder θ π Z C) ≤ μ := by
  have l := le.trans ((_root_.Order.le_succ _).trans_eq eq)
  have inf := A.high.unct.le.trans l
  let f (x : PickOrder θ π Z C) : R × {s : Set (I × Stem ρ) // #s ≤ κ} :=
    (x.first,⟨x.graph,mk_range_le.trans (x.small.le.trans (A.lt.le.trans le))⟩)
  have inj : Function.Injective f := by
    intro x y e
    have h : x.graph = y.graph := congrArg (fun z => z.2.val) e
    have sub (x : PickOrder θ π Z C) : Prod.fst '' x.graph = x.supp := by
      ext i
      constructor
      · rintro ⟨_,⟨j,rfl⟩,rfl⟩
        exact j.property
      · exact fun m => ⟨_,⟨⟨i,m⟩,rfl⟩,rfl⟩
    have d := (sub x).symm.trans ((congrArg (Prod.fst '' ·) h).trans (sub y))
    refine PickOrder.ext (congrArg Prod.fst e) d ?_
    cases x
    cases y
    simp only at d
    subst_vars
    apply heq_of_eq
    funext i
    unfold graph at h
    obtain ⟨j,hj⟩ := Set.ext_iff.mp h _ |>.mp (mem_range_self i)
    obtain rfl := Subtype.ext (congrArg Prod.fst hj)
    exact (congrArg Prod.snd hj).symm
  exact (mk_le_of_injective inj).trans (Iteration.ListName.prod inf sm
    (bounded inf pow (Iteration.ListName.prod inf many (A.stems.trans l))))

end PickOrder

end Continuum.Preparation
end
