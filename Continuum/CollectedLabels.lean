import Continuum.AdjustedChain

/-! # Collecting representative conditions for bounded antichain labels -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {i j n : ℕ}

open Iteration.Final (Same reads reads_iff)
open BooleanTest (lit)
variable {J : Type} {p q : P}

open BooleanTest StationaryName
variable {R : Type} [Preorder R] {π : Projection R P} {r : R}


theorem Hits.collect (H : Hits P (Order.succ μ) R) (inf : ℵ₀ ≤ μ)
    (cp : ClosurePoints (Order.succ μ) P) (cap : CollectsAt μ P)
    (cc : π.QuotientCC (Order.succ μ)) : CollectsAt μ R := by
  intro I sz S r
  choose T sub anti pred using fun i => antichain (S i)
  have reg : RegularHeight (Order.succ μ) := ⟨isRegular_succ inf,inf.trans_lt (Order.lt_succ _)⟩
  obtain ⟨p,l,b,g⟩ := H.bound reg cp (Order.lt_succ_iff.mpr sz) cc T anti (π.proj r)
  let L := I × Set.Iio b
  let V (i : L) := {z : P | ∃ x, (H.active π (T i.1) i.2.val x).atCond z}
  have sm : #L ≤ μ := Iteration.ListName.prod inf sz (Order.lt_succ_iff.mp (Index.small b))
  obtain ⟨q,d,U,sub',small,cover⟩ := cap.select inf sm V p
  let M := Σ j, ↥(U j)
  choose x hx using fun j : M => sub' _ j.2.property
  obtain ⟨s,k,e⟩ := π.lift r q (d.trans l)
  refine ⟨s,k,fun i => T i ∩ Set.range x,fun i _ m => sub i m.1,?_,?_⟩
  · exact fun _ => (mk_le_mk_of_subset Set.inter_subset_right).trans (mk_range_le.trans small)
  intro i u h m
  obtain ⟨t,y,v,a,f⟩ := pred i u m
  obtain ⟨z,j,o,b'⟩ := H.first_onto t (π.proj v)
  have zq := j.trans ((π.mono (a.trans h)).trans e)
  obtain ⟨w,wv,wz⟩ := π.lift _ _ j
  have hit : (H.active π (T i) o t).atCond (π.proj w) :=
    ⟨⟨Value.down _ wz b',fun _ c => ⟨_,le_rfl,c.trans (π.mono (wv.trans f))⟩⟩,y⟩
  let key : L := (i,⟨o,g _ (wz.trans (zq.trans d)) i o t hit⟩)
  obtain ⟨p',m',z',u',v'⟩ := cover key _ (wz.trans zq) ⟨t,hit⟩
  let a' : M := ⟨key,p',m'⟩
  have eq : x a' = t := H.single o _ _ z' (Value.down _ v' (hx a').1.1.1)
    (Value.down _ u' hit.1.1.1)
  exact ⟨t,⟨y,a',eq⟩,v,a,f⟩



theorem Dense.collect {D : Set R} (d : ∀ x, ∃ y ∈ D, y ≤ x) (cap : CollectsAt μ D) :
    CollectsAt μ R := by
  intro I sz S r
  let T (i : I) := {y : D | ∃ t ∈ S i, y.val ≤ t}
  obtain ⟨x,m,l⟩ := d r
  obtain ⟨q,k,U,sub,small,cover⟩ := cap I sz T ⟨x,m⟩
  choose f mem le using fun i (y : U i) => sub i y.property
  refine ⟨q.val,le_trans k l,fun i => Set.range (f i),?_,fun i => mk_range_le.trans (small i),?_⟩
  · rintro i _ ⟨y,rfl⟩
    exact mem i y
  · intro i s h a
    obtain ⟨v,b,g⟩ := d s
    obtain ⟨w,u,t,c,e⟩ := cover i ⟨v,b⟩ (g.trans h) ⟨s,a,g⟩
    exact ⟨_,Set.mem_range_self (⟨w,u⟩ : U i),t.val,le_trans c g,le_trans e (le i ⟨w,u⟩)⟩

theorem Iterated.quotient_collect (it : Iterated n P) (lt : i < n)
    (size : DenseSize (width (i+1)) R) (cc : π.QuotientCC (height (i+1))) :
    CollectsAt (width i) R := by
  obtain ⟨D,sz,d⟩ := size
  obtain ⟨H⟩ := it.data.collapsed (i+1) lt _ sz
  exact Dense.collect d (H.collect (infinite _) (it.points i) (it.collect i) (Dense.chain d cc))

end Continuum.Preparation.Batch
end
