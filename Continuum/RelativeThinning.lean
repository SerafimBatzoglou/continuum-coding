import Continuum.AdjustedRegularity
import Continuum.KnasterProjection

/-! # Relative chain conditions above a projection of a small times closed product -/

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


open Set

/-- Require the pairwise joins only on a dense family. -/
def ThinDense (π : Projection R P) (κ : Cardinal.{0}) :=
  ∃ G : Set R, (∀ r, ∃ s ∈ G, s ≤ r) ∧
    ∀ {I : Type} (f : I → R), (∀ i, f i ∈ G) → κ ≤ #I →
      ∃ T : Set I, κ ≤ #T ∧ ∀ i ∈ T, ∀ j ∈ T, π.JoinOver (f i) (f j)

theorem sequence_over_product (σ : Projection X P) (onto : Function.Surjective σ.proj)
    {Z : Type} [Preorder Z] (e : X ≃o Y × Z) (cl : ShortClosed κ Z)
    (p : P) (D : Index κ → P → Prop)
    (dense : ∀ i q, q ≤ p → ∃ r ≤ q, D i r) :
    ∃ f : Index κ → P, ∃ g : Index κ → Y, (∀ i, f i ≤ p ∧ D i (f i)) ∧
      ∀ i j, g i = g j → Compatible (f i) (f j) := by
  obtain ⟨x,rfl⟩ := onto p
  let A (i : Index κ) (z : Z) := ∃ y : Y, ∃ r ≤ σ.proj x, D i r ∧ σ.proj (e.symm (y,z)) ≤ r
  have den (i z) (l : z ≤ (e x).2) : ∃ w ≤ z, A i w := by
    let u := e.symm ((e x).1,z)
    have le : u ≤ x := (e.symm_apply_le).mpr ⟨le_rfl,l⟩
    obtain ⟨r,k,m⟩ := dense i _ (σ.mono le)
    obtain ⟨v,d,b⟩ := σ.lift _ _ k
    have vu : e v ≤ ((e x).1,z) := (e.le_symm_apply).mp d
    exact ⟨(e v).2,vu.2,(e v).1,r,k.trans (σ.mono le),m,by simpa using b⟩
  obtain ⟨z,anti,ok⟩ := cl.sequence _ A den
  choose g f l h sub using fun i => (ok i).2
  refine ⟨f,g,fun i => ⟨l i,h i⟩,fun i j eq => ?_⟩
  obtain ⟨k,u,v⟩ := anti.directed_ge i j
  refine ⟨σ.proj (e.symm (g i,z k)),?_,?_⟩
  · exact (σ.mono (e.symm.monotone (show (g i,z k) ≤ (g i,z i) from ⟨le_rfl,u⟩))).trans (sub i)
  · rw [eq]
    exact (σ.mono (e.symm.monotone (show (g j,z k) ≤ (g j,z j) from ⟨le_rfl,v⟩))).trans (sub j)



theorem ThinDense.quotient (it : Iterated n P) (h : ThinDense π (height (j+1))) :
    π.QuotientCC (height (j+1)) := by
  obtain ⟨G,dense,thin⟩ := h
  obtain ⟨σ,onto⟩ := it.presentation
  intro p A act conflict
  by_contra! bad
  let D (a : Index (height (j+1))) (q : P) :=
    ∃ i x y, a ≤ i ∧ y ∈ G ∧ y ≤ x ∧ q ≤ π.proj y ∧ (A i x).atCond q
  have den (a q) (l : q ≤ p) : ∃ r ≤ q, D a r := by
    obtain ⟨r,k,i,x,g,b⟩ := bad q l a
    obtain ⟨s,d,u⟩ := act r (k.trans l) i x g _ le_rfl
    obtain ⟨t,m,w⟩ := π.lift _ _ u
    obtain ⟨y,e,f⟩ := dense t
    have le := (π.mono f).trans (w.trans d)
    exact ⟨_,le.trans k,i,x,y,b,e,f.trans m,le_rfl,Value.down _ le g⟩
  obtain ⟨q,g,ok,join⟩ := sequence_over_product σ onto (cut n j) (tail_closed n j) p D den
  choose i x y l good sub m b using fun a => (ok a).2
  have co : IsCofinal (range i) := fun a => ⟨_,mem_range_self a,l a⟩
  have big := (height_reg j).cof_eq.ge.trans (Order.cof_le co)
  choose f hf using fun a : range i => a.property
  obtain ⟨T,t,u⟩ := thin (fun a => y (f a)) (fun _ => good _) big
  obtain ⟨S,st,s,eq⟩ := Delta.thin (infinite j) T (Order.succ_le_iff.mp t)
    (fun a => g (f a)) (small_first n j)
  have un : S.Infinite := fun fin =>
    (lt_aleph0_iff_set_finite.mpr fin).not_ge ((infinite j).trans s.le)
  obtain ⟨a,ha,c,hc,ne⟩ := un.nontrivial
  obtain ⟨r,ra,rc⟩ := join (f a) (f c) (eq a ha c hc)
  obtain ⟨z,za,zc,w⟩ := u a (st ha) c (st hc) r (ra.trans (m _)) (rc.trans (m _))
  have diff : i (f a) ≠ i (f c) := by rw [hf,hf]; exact fun e => ne (Subtype.ext e)
  exact conflict _ (w.trans (ra.trans (ok _).1)) _ _ diff _ _
    (Value.down _ (w.trans ra) (b _)) (Value.down _ (w.trans rc) (b _))
    z (za.trans (sub _)) (zc.trans (sub _)) (le_cone.mp le_rfl)

end Continuum.Preparation.Batch
end
