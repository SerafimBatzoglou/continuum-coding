import SingularPrepareCof
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Prepare
open Continuum Cardinal Set Value Preparation Batch
open SingularProduct (Through RegularIn)
open SingularProduct.Moving.Bound (Possible Hit)
local notation "Ix" => Continuum.Index
variable {P I J Y : Type} [Preorder P] {p q : P}
    {ν Δ μ : Cardinal.{0}} {α β : Ordinal.{0}}


open SingularProduct.Moving.Bound
variable {R : J → Y → Prop}

def RegularAt (μ : Cardinal.{0}) (p : P) :=
  ∀ q ≤ p, ∀ α < μ.ord, ¬ cof α μ.ord q

theorem regularIn (r : ∀ p : P, RegularAt ν p) : RegularIn ν P := by
  intro α l p f tot one large
  apply r p p le_rfl α l
  refine ⟨f,⟨tot,one⟩,?_⟩
  intro j t k
  obtain ⟨s,b,i,d⟩ := (some_at ..).mp (large j) t k
  obtain ⟨v,e,y,m⟩ := (some_at ..).mp d s le_rfl
  exact ⟨v,e.trans b,i,y.val,m,y.property⟩

theorem full (inf : ℵ₀ ≤ ν) (n : Next ν μ p) (co : cof ν.ord μ.ord p) :
    onto ν.ord μ.ord p := by
  obtain ⟨g,d,h⟩ := co
  choose f one hits using fragments inf n
  obtain ⟨e⟩ : Nonempty (Ix ν ≃ (Ix ν × Ix ν)) := Cardinal.eq.mp (by
    simp only [mk_prod,Cardinal.lift_id,mk_ord_toType,mul_eq_self inf])
  let F (i : Ix ν) (y : Ix μ) := ⨆ x, g (e i).1 x ⊓ f x (e i).2 y
  apply First.totalize (show 0 < μ.ord by
    rw [← ord_zero]
    exact ord_lt_ord.mpr (aleph0_pos.trans_le (inf.trans n.lt.le))) F
  · intro q l i y z a b
    obtain ⟨r,k,t,c,v⟩ := (some_at ..).mp a q le_rfl
    obtain ⟨s,j,u,m,w⟩ := (some_at ..).mp b r k
    obtain rfl := d.single s (j.trans (k.trans l)) _ t u ((g _ t).down j c) m
    exact one t s (j.trans (k.trans l)) _ _ _ ((f t _ y).down j v) w
  intro y
  apply (some_at ..).mpr
  intro q l
  obtain ⟨r,k,i,x,m,b⟩ := h y q l
  obtain ⟨s,j,t,z,a,rfl⟩ := hits x y b r (k.trans l)
  refine ⟨s,j.trans k,e.symm (i,t),?_⟩
  simp only [F,Equiv.apply_symm_apply]
  exact le_iSup (fun u => g i u ⊓ f u t y) x s ⟨(g i x).down j m,a⟩

theorem Next.regular (inf : ℵ₀ ≤ ν) (n : Next ν μ p) : RegularAt μ p := by
  intro q l α k h
  exact n.stop _ l (full inf (n.down l) (shorten inf (n.down l) k h))

end Singular.Wide.Prepare
end
