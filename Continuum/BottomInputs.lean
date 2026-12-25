import Continuum.SplitLayer

/-! # Numbering the named levels of the prepared bottom trees -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points mono strict)
open FiniteHeight.Tower (inf regular)
open Iteration.Prescribe (compose)
variable {P R E : Type} [Preorder P] [Preorder R] {m : ℕ}
open Iteration (Label Point NumberedName TreeInput firstLevel height BijectionAt)
open Stem
variable {G : Arithmetic (base 0) (base 1)} {N : Stem (base 1) → Value P}
    {π : Projection R P} {x y : Point} {s t : Stem (base 1)} {p : P}

namespace Bottom

def nodes (a : Approx (base 0) (base 1)) (h : Label) := {s ∈ a.body | s.ht = h}

theorem size (a : Approx (base 0) (base 1)) (h : Label) (l : h ≤ a.height)
    (u : height firstLevel ≤ h) : #(nodes a h) = ℵ₀ := by
  have upper : nodes a h ⊆ (fun z => cut z h) '' a.top := by
    rintro s ⟨⟨_,z,hz,fit⟩,rfl⟩
    exact ⟨z,hz,fit.eq⟩
  refine le_antisymm ((mk_le_mk_of_subset upper).trans
    (mk_image_le.trans (a.size.trans_eq FiniteHeight.base0))) ?_
  have big : ℵ₀ ≤ #(Iio h) := by
    apply le_trans _ (mk_le_mk_of_subset (Iio_subset_Iio u))
    rw [← Index.rank_card,height,Packing.lift_eq,max_self,firstLevel,Index.rank_ofOrd,
      Ordinal.card_omega0]
  obtain ⟨v,m⟩ := a.inhabited
  choose f ok agree diff using fun i : Iio h => a.split v m i.val (i.property.trans_le l)
  let g (i : Iio h) : nodes a h := ⟨cut (f i) h,Approx.project (ok i) l,rfl⟩
  have sep (i j : Iio h) (d : i < j) (e : g i = g j) : False := by
    have ne : i.val ∈ f i ↔ i.val ∈ f j := by
      simpa [g,cut,i.property] using Set.ext_iff.mp (congrArg (fun z => z.val.bits) e) i.val
    have eq : i.val ∈ f j ↔ i.val ∈ v := by
      have a : f j ∩ Iio j.val = v ∩ Iio j.val := agree j
      simpa [show i.val < j.val from d] using Set.ext_iff.mp a i.val
    exact iff_not_self (((ne.trans eq).symm).trans (diff i))
  apply big.trans
  apply mk_le_of_injective (f := g)
  intro i j e
  rcases lt_trichotomy i j with d|d|d
  · exact (sep i j d e).elim
  · exact d
  · exact (sep j i d e.symm).elim

def input (d : Displayed G N) : TreeInput P where
  Z := relation G N
  proper := d.proper
  above p i j x lt m := by
    obtain ⟨s,f,rfl,rfl⟩ := (level_at G).mp m
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,k,a,u,g⟩ := d q j
    obtain ⟨t,ht,e,v⟩ := Approx.extend
      ((g r le_rfl s lt.le).mp (Value.down _ (k.trans l) f)) lt.le u
    have n := (g r le_rfl t e.le).mpr ht
    exact ⟨r,k,_,(level_at G).mpr ⟨_,n,e,rfl⟩,
      (pred_at G).mpr ⟨_,_,Value.down _ (k.trans l) f,n,rfl,rfl,lt.trans_eq e.symm,v⟩⟩
  count i hi p := by
    obtain ⟨q,l,a,u,g⟩ := d p i
    obtain ⟨e⟩ := Cardinal.eq.mp (mk_nat.trans (size a i u hi).symm)
    let b (n : ℕ) := G.code (e n).val
    have inj : Function.Injective b := fun _ _ h => e.injective (Subtype.ext (G.code.injective h))
    refine ⟨q,l,fun n x => Value.const P (b n = x),⟨?_,?_,?_,?_⟩⟩
    · exact fun n => Game.pick_at (b n) rfl
    · intro r k n x eq
      obtain rfl : b n = x := eq
      have h := (e n).property
      exact (level_at G).mpr ⟨_,(g r k _ h.2.le).mpr h.1,h.2,rfl⟩
    · rintro r k n m x y eq eq'
      obtain rfl : b n = x := eq
      obtain rfl : b m = y := eq'
      exact ⟨congrArg b,@inj _ _⟩
    · intro r k x m
      obtain ⟨s,n,f,rfl⟩ := (level_at G).mp m
      obtain ⟨j,h⟩ := e.surjective ⟨s,(g _ k s f.le).mp n,f⟩
      exact Game.pick_at j (congrArg (fun z : nodes a i => G.code z.val) h)

end Bottom

end Continuum.Preparation
end
