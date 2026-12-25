import Continuum.LowerTraces
import Continuum.QuotientBounds

/-! # Bounding indexed quotient antichains over the adjustment -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
variable {θ τ ρ : Cardinal.{0}} {P V I X Y : Type} [Preorder P]
  {p q r : P} {s : X → Set V} {idx : X → Index ρ} {W : X → P → Prop} {root : Set V}

variable {R : Type} [Preorder R] {π : Projection R P} {β : Cardinal.{0}}

namespace Pools

theorem successive (s : Pools P θ τ ρ) {rel : X → X → Prop}
    (h : Extensible ρ p W rel) :
    ∃ F : Index ρ → DecisionRow p W, ∀ i j, i < j → InOrder rel (F i) (F j) := by
  obtain ⟨o⟩ := Index.nonempty s.high.unct.le
  have step (i : Index ρ) (H : Iio i → DecisionRow p W) :
      ∃ D : DecisionRow p W, ∀ j, InOrder rel (H j) D := by
    let F (q : P) (x : X) := q ≤ p ∧ W x q ∧
      ∀ j (b : (H j).row.dom), Compatible b.val q → rel ((H j).val b) x
    obtain ⟨D,g,v⟩ := row_select (p := p) F (by
      intro q l
      obtain ⟨r,d,_,S,k,m⟩ := s.capture_rows (s.reduce (Index.small i))
        (fun j => (H j).row) (fun j t => {(H j).val t})
        (fun _ _ => mk_lt_aleph0.le.trans s.inf) (fun _ _ => o) q
      obtain ⟨t,e,x,u,f⟩ := h r (d.trans l) S (k.trans_lt s.gap)
      refine ⟨t,e.trans d,x,e.trans (d.trans l),u,?_⟩
      rintro j b ⟨z,y,w⟩
      exact f _ ((m j b ⟨z,y,w.trans e⟩).2 rfl))
    exact ⟨⟨D,g,fun j => (v j).2.1,fun j => (v j).1⟩,fun j b t => (v t).2.2 j b⟩
  choose next ok using step
  let F := wellFounded_lt.fix (C := fun _ : Index ρ => DecisionRow p W)
    (fun i g => next i (fun j => g j.val j.property))
  have eq (j) : F j = next j (fun a => F a.val) := WellFounded.fix_eq _ _ _
  exact ⟨F,fun i j l => by rw [eq j]; exact ok j (fun a => F a.val) ⟨i,l⟩⟩

theorem labels (s : Pools P θ τ ρ) (cc : π.QuotientCC ρ) (p : P) (A : I → R → Value P)
    (act : ∀ q ≤ p, ∀ i x, (A i x).atCond q → (cone (π.proj x)).atCond q)
    (conflict : ∀ q ≤ p, ∀ i j, i ≠ j → ∀ x y, (A i x).atCond q → (A j y).atCond q →
      ∀ z ≤ x, z ≤ y → ¬ (cone (π.proj z)).atCond q) :
    ∃ q ≤ p, ∃ S : Set I, #S ≤ τ ∧ ∀ r ≤ q, ∀ i x, (A i x).atCond r → i ∈ S := by
  by_contra! bad
  let W (x : I × R) (q : P) := q ≤ π.proj x.2 ∧ (A x.1 x.2).atCond q
  have many : Extensible ρ p W (fun x y => x.1 ≠ y.1) := by
    intro q l U sz
    obtain ⟨r,d,i,x,m,n⟩ := bad q l (Prod.fst '' U) (mk_image_le.trans (s.reduce sz))
    obtain ⟨t,k,g⟩ := act _ (d.trans l) i x m _ le_rfl
    exact ⟨t,k.trans d,(i,x),⟨g,Value.down _ k m⟩,fun y w e => n ⟨y,w,e⟩⟩
  obtain ⟨F,f⟩ := s.successive many
  let Y (i : Index ρ) x := Value.close fun q => ∃ a, q ≤ a.val ∧ ((F i).val a).2 = x
  obtain ⟨q,l,b,h⟩ := cc p Y (by
    intro q _ i x m r d
    obtain ⟨z,k,a,g,rfl⟩ := m r d
    exact ⟨z,k,g.trans ((F i).ok a).1⟩) (by
      intro q l i j ne x y m n z d e g
      obtain ⟨r,k,a,u,rfl⟩ := m q le_rfl
      obtain ⟨t,v,b,w,rfl⟩ := n r k
      have co : Compatible a.val b.val := ⟨t,v.trans u,w⟩
      have diff : ((F i).val a).1 ≠ ((F j).val b).1 := by
        rcases lt_or_gt_of_ne ne with lt|lt
        · exact f i j lt a b co
        exact (f j i lt b a ⟨t,w,v.trans u⟩).symm
      exact conflict t ((v.trans k).trans l) _ _ diff _ _
        (Value.down _ (v.trans u) ((F i).ok a).2) (Value.down _ w ((F j).ok b).2)
        z d e (Value.down _ (v.trans k) g))
  obtain ⟨r,m,t,k,y⟩ := (F b).row.pred q l
  exact (lt_irrefl b) (h t k b ((F b).val ⟨r,m⟩).2
    (fun z e => ⟨z,le_rfl,⟨r,m⟩,e.trans y,rfl⟩))

theorem widen (s : Pools P θ τ ρ) (cc : π.QuotientCC ρ)
    (high : RegularHeight β) (le : ρ ≤ β) : π.QuotientCC β := by
  intro p X act conflict
  obtain ⟨q,l,S,sz,w⟩ := s.labels cc p X act conflict
  obtain ⟨b,h⟩ := high.strict_bound ((sz.trans_lt s.gap).trans_le le) Subtype.val
  exact ⟨q,l,b,fun r d i x m => h ⟨i,w r d i x m⟩⟩

theorem retain (s : Pools P θ τ ρ) (cc : π.QuotientCC ρ) (le : τ ≤ β)
    (cap : CollectsAt β P) : CollectsAt β R := by
  intro J sz S r
  choose T sub anti pred using fun i => antichain (S i)
  let D (i : J) := {p | ∃ U : Set R, #U ≤ τ ∧ ∀ x ∈ T i, Compatible p (π.proj x) → x ∈ U}
  have many (i p) : ∃ q ≤ p, q ∈ D i := by
    let A (x y : R) := cone (π.proj x) ⊓ Value.const P (x = y ∧ x ∈ T i)
    obtain ⟨q,l,U,small,v⟩ := s.labels cc p A (by
      intro q _ x y m
      obtain ⟨rfl,_⟩ := show x = y ∧ x ∈ T i from m.2
      exact m.1) (by
        intro q _ x y ne a b m n z d e _
        obtain ⟨rfl,k⟩ := show x = a ∧ x ∈ T i from m.2
        obtain ⟨rfl,h⟩ := show y = b ∧ y ∈ T i from n.2
        exact anti i k h ne ⟨z,d,e⟩)
    refine ⟨q,l,U,small,?_⟩
    rintro x m ⟨t,d,e⟩
    exact v t d x x ⟨fun _ k => ⟨_,le_rfl,k.trans e⟩,rfl,m⟩
  obtain ⟨q,k,M,small,sz',h⟩ := cap.select (s.inf.trans le) sz D (π.proj r)
  let X := Σ i, ↥(M i)
  choose U z g using fun x : X => small x.1 x.2.property
  have size := Delta.union_bound (s.inf.trans le) sz' (f := U) (fun x => (z x).trans le)
  obtain ⟨w,d,e⟩ := π.lift _ _ k
  refine ⟨w,d,fun i => T i ∩ ⋃ x, U x,fun i _ m => sub i m.1,
    fun _ => (mk_le_mk_of_subset inter_subset_right).trans size,?_⟩
  intro i t l m
  obtain ⟨x,n,a,b,c⟩ := pred i t m
  obtain ⟨p,f,j⟩ := many i (π.proj a)
  obtain ⟨y,u,o,v,r'⟩ := h i p (f.trans ((π.mono (b.trans l)).trans e)) j
  let key : X := ⟨i,y,u⟩
  exact ⟨x,⟨n,mem_iUnion.mpr ⟨key,g key x n ⟨o,r',v.trans (f.trans (π.mono c))⟩⟩⟩,a,b,c⟩

end Pools

end Continuum.Preparation.Batch
end
