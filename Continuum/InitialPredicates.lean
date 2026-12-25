import Continuum.TreePredicates

/-! # The tree axioms follow from bounded decisions in every further extension -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points)
variable {i m : ℕ} {θ : Cardinal.{0}} {P R I : Type} [Preorder P] [Preorder R]
    {A : Arithmetic θ (base i)} {Z : I → Stem (base i) → Value P}
    {p : P} {x y : Points i} {N : Stem (base i) → Value P}

open Stem BooleanTest.Game

def Displayed (_A : Arithmetic θ (base i)) (N : Stem (base i) → Value P) :=
  ∀ p h, ∃ q ≤ p, ∃ a : Approx θ (base i), h ≤ a.height ∧
    ∀ r ≤ q, ∀ s : Stem (base i), s.ht ≤ h → ((N s).atCond r ↔ s ∈ a.body)

theorem TreesAt.displayed (h : TreesAt A Z) (j : I) : Displayed A (Z j) :=
  fun p => h.initial p j

theorem Displayed.lift (h : Displayed A N) (π : Projection R P) :
    Displayed A (fun s => pull π (N s)) := by
  intro p k
  obtain ⟨q,l,a,m,g⟩ := h (π.proj p) k
  obtain ⟨r,u,v⟩ := π.lift p q l
  exact ⟨r,u,a,m,fun t d => g _ ((π.mono d).trans v)⟩

theorem Displayed.down (h : Displayed A N) {s t : Stem (base i)} (l : s ≤ t) : N s ≤ N t := by
  intro p a
  apply Value.regular
  intro q k
  obtain ⟨r,d,T,_,m⟩ := h q s.ht
  exact ⟨r,d,(m _ le_rfl _ l.1).mpr (Approx.downward
    ((m _ le_rfl _ le_rfl).mp (Value.down _ (d.trans k) a)) l)⟩

theorem Displayed.proper (h : Displayed A N) (p : P) : Proper (relation A N) p := by
  constructor
  · intro q _ x y
    constructor
    · rintro ⟨a,b⟩
      obtain ⟨s,rfl,m⟩ := (encoded_at A).mp a
      exact ⟨b,pick_at s.ht ((level_at A).mpr ⟨s,m,rfl,rfl⟩)⟩
    · rintro ⟨d,a⟩
      refine ⟨Value.regular _ ?_,d⟩
      intro r k
      obtain ⟨t,e,j,g⟩ := (some_at ..).mp a r k
      exact ⟨t,e,g.1⟩
  · intro j
    apply (some_at ..).mpr
    intro q _
    obtain ⟨r,k,T,l,m⟩ := h q j
    obtain ⟨b,e⟩ := T.inhabited
    have node := (m r le_rfl _ le_rfl).mpr (Approx.project e l)
    exact ⟨r,k,_,(level_at A).mpr ⟨_,node,rfl,rfl⟩⟩
  · intro q _ j k x a b
    obtain ⟨s,_,rfl,rfl⟩ := (level_at A).mp a
    obtain ⟨t,_,rfl,e⟩ := (level_at A).mp b
    exact congrArg ht (A.code.injective e).symm
  · intro q _ x y a r k
    obtain ⟨s,t,m,n,rfl,rfl,l,_⟩ := (pred_at A).mp a
    exact ⟨r,le_rfl,_,_,(level_at A).mpr ⟨_,Value.down _ k m,rfl,rfl⟩,
      (level_at A).mpr ⟨_,Value.down _ k n,rfl,rfl⟩,l⟩
  · intro q _ x y z a b
    obtain ⟨s,t,m,_,rfl,rfl,l,u⟩ := (pred_at A).mp a
    obtain ⟨w,v,_,n,e,rfl,k,d⟩ := (pred_at A).mp b
    obtain rfl := A.code.injective e
    exact (pred_at A).mpr ⟨_,_,m,n,rfl,rfl,l.trans k,d.trans u⟩
  · intro q _ j k y l a
    obtain ⟨s,m,rfl,rfl⟩ := (level_at A).mp a
    let t := cut s.bits j
    have le : s ≤ t := ⟨l.le,rfl⟩
    have w := h.down le q m
    exact pick_at (A.code t) ⟨(level_at A).mpr ⟨_,w,rfl,rfl⟩,
      (pred_at A).mpr ⟨_,_,w,m,rfl,rfl,l,le⟩⟩
  · intro q _ j x y z a b c d
    obtain ⟨s,t,m,_,rfl,rfl,_,u⟩ := (pred_at A).mp b
    obtain ⟨w,v,n,_,rfl,e,_,k⟩ := (pred_at A).mp d
    obtain rfl := A.code.injective e
    obtain ⟨_,_,e,f⟩ := (level_at A).mp a
    obtain ⟨_,_,g,o⟩ := (level_at A).mp c
    obtain rfl := A.code.injective f
    obtain rfl := A.code.injective o
    exact congrArg A.code (same ⟨_,u,k⟩ (e.trans g.symm))
  · intro q _ x y z a b
    obtain ⟨s,t,m,_,rfl,rfl,_,u⟩ := (pred_at A).mp a
    obtain ⟨w,v,n,_,rfl,e,_,k⟩ := (pred_at A).mp b
    obtain rfl := A.code.injective e
    rcases lt_trichotomy s.ht w.ht with l|l|l
    · exact Or.inr (left_at ((pred_at A).mpr ⟨_,_,m,n,rfl,rfl,l,u.2.compare k.2 l.le⟩))
    · exact Or.inl (congrArg A.code (same ⟨_,u,k⟩ l))
    · exact Or.inr (right_at ((pred_at A).mpr ⟨_,_,n,m,rfl,rfl,l,k.2.compare u.2 l.le⟩))

end Continuum.Preparation
end
