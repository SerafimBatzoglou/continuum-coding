import SingularPrepareNext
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

theorem composePossible (a : onto α β p) (b : Possible β.ToType R p) : Possible α.ToType R p := by
  obtain ⟨f,F,hit⟩ := a
  obtain ⟨g,G,large⟩ := b
  let h (i : α.ToType) (j : Y) := ⨆ t, f i t ⊓ g t j
  refine ⟨h,⟨?_,?_⟩,?_⟩
  · intro i
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,k,t,a⟩ := (some_at ..).mp (F.total i) q l
    obtain ⟨u,d,y,b⟩ := (some_at ..).mp (G.total t) r (k.trans l)
    exact ⟨u,d.trans k,y,(le_iSup (fun z => f i z ⊓ g z y) t) u ⟨(f i t).down d a,b⟩⟩
  · intro q l i x y a b
    obtain ⟨r,k,t,c,d⟩ := (some_at ..).mp a q le_rfl
    obtain ⟨u,j,v,e,m⟩ := (some_at ..).mp b r k
    obtain rfl := F.single u (j.trans (k.trans l)) i t v ((f i t).down j c) e
    exact G.single u (j.trans (k.trans l)) _ _ _ ((g t x).down j d) m
  intro x q l
  obtain ⟨r,k,t,y,b,e⟩ := large x q l
  obtain ⟨s,j,i,v,a,rfl⟩ := hit t r (k.trans l)
  exact ⟨s,j.trans k,i,y,(le_iSup (fun z => f i z ⊓ g z y) t) s ⟨a,(g t y).down j b⟩,e⟩

theorem shorten (inf : ℵ₀ ≤ ν) (n : Next ν μ p) (lt : α < μ.ord)
    (co : cof α μ.ord p) : cof ν.ord μ.ord p := by
  by_cases a : α = 0
  · obtain ⟨j⟩ := Continuum.Index.nonempty (inf.trans n.lt.le)
    obtain ⟨_,_,k⟩ := co
    obtain ⟨_,_,i,_⟩ := k j p le_rfl
    exact (not_lt_of_ge (show (0 : Ordinal.{0}) ≤ i.toOrd.val from zero_le)
      ((show i.toOrd.val < α from i.toOrd.property).trans_eq a)).elim
  exact composePossible (n.lower α (pos_of_ne_zero a) lt) co

theorem fragments (inf : ℵ₀ ≤ ν) (n : Next ν μ p) (x : Ix μ) :
    ∃ f : Ix ν → Ix μ → Value P,
      (∀ q ≤ p, ∀ i y z, (f i y).atCond q → (f i z).atCond q → y = z) ∧
      ∀ y ≤ x, Hit f p (Eq y) := by
  let β := Order.succ (Continuum.Index.rank x)
  have k : β < μ.ord :=
    (isSuccLimit_ord (inf.trans n.lt.le)).succ_lt (Continuum.Index.rank_lt _)
  obtain ⟨f,d,h⟩ := n.lower β (zero_le.trans_lt (Order.lt_succ _)) k
  let e (t : β.ToType) : Ix μ := Continuum.Index.ofOrd _ (t.toOrd.property.trans k)
  refine ⟨_,(SingularProduct.push_fn d e).single,?_⟩
  intro y l q j
  have m : Continuum.Index.rank y < β :=
    (l.eq_or_lt.elim (fun t => (congrArg _ t).le) (fun t => (Continuum.Index.rank_lt_rank.mpr t).le)).trans_lt
      (Order.lt_succ _)
  let t : β.ToType := Ordinal.ToType.mk ⟨Continuum.Index.rank y,m⟩
  obtain ⟨r,u,i,v,b,rfl⟩ := h t q j
  refine ⟨r,u,i,_,SingularProduct.push_le _ _ _ _ r b,?_⟩
  exact Ordinal.ToType.mk.symm.injective (Subtype.ext (by simp [e,t,Continuum.Index.ofOrd,
    Continuum.Index.rank,Ordinal.ToType.toOrd]))

end Singular.Wide.Prepare
end
