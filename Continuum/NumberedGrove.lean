import Continuum.InfiniteNamedLevels

/-! # Numbering the actual adjusted trees for the decided finite support iteration -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


variable {B : Levels P θ ρ} {C : Node θ ρ ↪ Index ρ}

theorem one_eq : height 1 = FiniteHeight.base 1 := by
  rw [← FiniteHeight.succ 0,FiniteHeight.base0]
  rfl

variable {L : Levels P (height 0) (FiniteHeight.base 1)}
  {E : Node (height 0) (FiniteHeight.base 1) ↪ Iteration.Label}

theorem Tree.fixed (g : Tree L) (d : NoLists P) (p : P) (h : Iteration.Label)
    (big : ℵ₀ ≤ #(Iio h)) :
    ∃ q ≤ p, #(present L h q) = ℵ₀ ∧
      ∀ r ≤ q, ∀ b, (node L (h,b)).atCond r → (node L (h,b)).atCond q := by
  have sz : #(Iio h) < height 1 := by rw [one_eq]; exact Index.small _
  obtain ⟨q,l,k⟩ := g.many le_rfl sz d p
  have size : #(Index (height 0)) = ℵ₀ := mk_ord_toType _
  obtain ⟨r,a,m⟩ := d (size.trans_lt (height_reg 0).unct) (fun b =>
      lit (node L (h,b))) q (by
    intro b
    apply (some_at ..).mpr
    intro s _
    obtain ⟨t,e,u|u⟩ := (node L (h,b)).casesAt s
    · exact ⟨t,e,true,u⟩
    exact ⟨t,e,false,u⟩)
  have sub : present L h q ⊆ present L h r := fun b => Value.down (node L (h,b)) a
  refine ⟨r,a.trans l,le_antisymm ((mk_set_le _).trans_eq size)
    ((big.trans k).trans (mk_le_mk_of_subset sub)),?_⟩
  intro s e b v
  obtain ⟨x,y⟩ := m b
  cases x
  · exact False.elim ((show (node L (h,b))ᶜ.atCond r from y) s e v)
  exact y

def Tree.input (g : Tree L) (d : NoLists P) (E : Node (height 0) (FiniteHeight.base 1) ↪
    Iteration.Label) : Iteration.TreeInput P where
  Z := bits E L
  proper p := (g.proper le_rfl E p).original
  above p i j x l m := by
    obtain ⟨v,n,rfl,rfl⟩ := level_at.mp m
    apply (some_at ..).mpr
    intro q k
    obtain ⟨r,w,b,a⟩ := g.above (Value.down _ k n) l
    exact ⟨r,w,_,level_at.mpr ⟨_,(edge_at.mp a).2.1,rfl,rfl⟩,edge_bits.mpr ⟨_,_,a,rfl,rfl⟩⟩
  count i hi p := by
    have big : ℵ₀ ≤ #(Iio i) := by
      apply le_trans _ (mk_le_mk_of_subset (Iio_subset_Iio hi))
      rw [← Index.rank_card,Iteration.height,Packing.lift_eq,max_self,Iteration.firstLevel,
        Index.rank_ofOrd,Ordinal.card_omega0]
    obtain ⟨q,k,sz,bound⟩ := g.fixed d p i big
    obtain ⟨e⟩ := Cardinal.eq.mp (mk_nat.trans sz.symm)
    let f (n : ℕ) := E (i,(e n).val)
    have inj : Function.Injective f := fun _ _ h =>
      e.injective (Subtype.ext (congrArg Prod.snd (E.injective h)))
    refine ⟨q,k,fun n x => Value.const P (f n = x),⟨fun n => pick_at (f n) rfl,?_,?_,?_⟩⟩
    · intro r l n x w
      obtain rfl : f n = x := w
      exact level_at.mpr ⟨_,Value.down _ l (e n).property,rfl,rfl⟩
    · rintro r l n m x y u v
      obtain rfl : f n = x := u
      obtain rfl : f m = y := v
      exact ⟨congrArg f,@inj _ _⟩
    intro r l x w
    obtain ⟨⟨j,b⟩,u,rfl,t⟩ := level_at.mp w
    obtain rfl : j = i := t
    obtain ⟨n,a⟩ := e.surjective ⟨b,bound r l b u⟩
    apply pick_at n
    change f n = _
    simp only [f,a]

end Continuum.Preparation.Batch.Grove
end
