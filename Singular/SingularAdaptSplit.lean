import SingularAdaptForest
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt
open Continuum Value Cardinal Set Preparation Preparation.Batch BooleanTest
open Iteration.Prescribe (compose)
local notation "H₁" => Continuum.Index ℵ₁
local notation "Ix" => Continuum.Index
variable {P R I J S : Type} [Preorder P] [Preorder R] [Preorder S]
  {π : Projection R P} {p : P} {r : R} {θ ρ κ τ : Cardinal.{0}}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

local notation "height" => Continuum.Preparation.Batch.height

structure Split (P : Type) [Preorder P] (κ : Cardinal.{0}) : Prop where
  inf : ℵ₀ ≤ κ
  data : ∃ (Y Z : Type) (_ : Preorder Y) (_ : Preorder Z) (_ : P ≃o Y × Z),
    #Y ≤ κ ∧ ShortClosed (Order.succ κ) Z

theorem Split.regular (s : Split P κ) : RegularHeight (Order.succ κ) :=
  ⟨isRegular_succ s.inf,s.inf.trans_lt (Order.lt_succ _)⟩

theorem Split.collection (s : Split P κ) : CollectsAt κ P := by
  obtain ⟨Y,Z,_,_,e,m,c⟩ := s.data
  let σ : Projection P P := ⟨id,fun _ _ l => l,fun _ q d => ⟨q,d,le_rfl⟩⟩
  exact collect_product s.regular c m e.symm σ Function.surjective_id

theorem Split.quotient (s : Split P κ) (h : ThinDense π (Order.succ κ)) :
    π.QuotientCC (Order.succ κ) := by
  obtain ⟨Y,Z,_,_,e,small,cl⟩ := s.data
  have reg := s.regular
  have inf := s.inf
  let σ : Projection P P := ⟨id,fun _ _ l => l,fun _ q d => ⟨q,d,le_rfl⟩⟩
  have onto : Function.Surjective σ.proj := Function.surjective_id
  obtain ⟨G,dense,thin⟩ := h
  intro p A act conflict
  by_contra! bad
  let D (a : Ix (Order.succ κ)) (q : P) :=
    ∃ i x y, a ≤ i ∧ y ∈ G ∧ y ≤ x ∧ q ≤ π.proj y ∧ (A i x).atCond q
  have den (a q) (l : q ≤ p) : ∃ r ≤ q, D a r := by
    obtain ⟨r,k,i,x,g,b⟩ := bad q l a
    obtain ⟨s,d,u⟩ := act r (k.trans l) i x g _ le_rfl
    obtain ⟨t,m,w⟩ := π.lift _ _ u
    obtain ⟨y,e,f⟩ := dense t
    have le := (π.mono f).trans (w.trans d)
    exact ⟨_,le.trans k,i,x,y,b,e,f.trans m,le_rfl,Value.down _ le g⟩
  obtain ⟨q,g,ok,join⟩ := sequence_over_product σ onto e cl p D den
  choose i x y l good sub m b using fun a => (ok a).2
  have co : IsCofinal (range i) := fun a => ⟨_,mem_range_self a,l a⟩
  have big := reg.cof_eq.ge.trans (Order.cof_le co)
  choose f hf using fun a : range i => a.property
  obtain ⟨T,t,u⟩ := thin (fun a => y (f a)) (fun _ => good _) big
  obtain ⟨S,st,s,eq⟩ := Delta.thin inf T (Order.succ_le_iff.mp t)
    (fun a => g (f a)) small
  have un : S.Infinite := fun fin =>
    (lt_aleph0_iff_set_finite.mpr fin).not_ge (inf.trans s.le)
  obtain ⟨a,ha,c,hc,ne⟩ := un.nontrivial
  obtain ⟨r,ra,rc⟩ := join (f a) (f c) (eq a ha c hc)
  obtain ⟨z,za,zc,w⟩ := u a (st ha) c (st hc) r (ra.trans (m _)) (rc.trans (m _))
  have diff : i (f a) ≠ i (f c) := by rw [hf,hf]; exact fun e => ne (Subtype.ext e)
  exact conflict _ (w.trans (ra.trans (ok _).1)) _ _ diff _ _
    (Value.down _ (w.trans ra) (b _)) (Value.down _ (w.trans rc) (b _))
    z (za.trans (sub _)) (zc.trans (sub _)) (le_cone.mp le_rfl)


end Singular.Signal.Adapt
end
