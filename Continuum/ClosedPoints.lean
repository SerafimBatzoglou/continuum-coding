import Continuum.QuotientChain
import Continuum.StationaryName
import Continuum.Size

/-! # Simultaneous closure points in the extension by a closed order and a chain condition -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal
variable {Y I : Type} [Preorder Y] {ρ : Cardinal.{0}}

theorem together (reg : RegularHeight ρ) (cl : ShortClosed ρ Y) (sz : #I < ρ)
    (y : Y) (d : I → Y → Prop) (dense : ∀ i z, z ≤ y → ∃ t ≤ z, d i t)
    (down : ∀ i z t, t ≤ z → d i z → d i t) :
    ∃ t ≤ y, ∀ i, d i t := by
  obtain ⟨e⟩ : Nonempty (I ↪ Index ρ) :=
    (le_def _ _).mp (sz.le.trans_eq (mk_ord_toType _).symm)
  let E (j : Index ρ) (z : Y) := ∀ i, e i = j → d i z
  have many (j z) (l : z ≤ y) : ∃ t ≤ z, E j t := by
    by_cases h : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := h
      obtain ⟨t,k,a⟩ := dense i z l
      exact ⟨t,k,fun b eq => e.injective eq ▸ a⟩
    · exact ⟨z,le_rfl,fun i eq => (h ⟨i,eq⟩).elim⟩
  obtain ⟨f,anti,g⟩ := cl.sequence y E many
  obtain ⟨a,ha⟩ := reg.strict_bound sz e
  exact ⟨f a,(g a).1,fun i => down i _ _ (anti (ha i).le) ((g (e i)).2 i rfl)⟩

end Continuum.Preparation.Batch

namespace Continuum.StationaryName
open Cardinal Set Value BooleanTest

variable {ρ : Cardinal.{0}} {P R : Type} [Preorder P] [Preorder R] {p q : R}
    {c d : Name ρ R}

/-- On a stronger cone find a common closure point for a small family
of partial functions. Decisions need not be dense or single-valued at
one input across incompatible conditions. -/
def ClosurePoints (ρ : Cardinal.{0}) (R : Type) [Preorder R] :=
  ∀ (U : Type), #U < ρ → ∀ (F : U → Index ρ → Index ρ → R → Prop),
    (∀ u i j k x y, F u i j x → F u i k y → Compatible x y → j = k) →
    ∀ (p : R) (b : Index ρ), ∃ q ≤ p, ∃ a > b,
      ∀ u i, i < a → ∀ j r, r ≤ q → F u i j r → j < a

theorem closure_points (reg : RegularHeight ρ) (π : Projection R P) (cl : ShortClosed ρ P)
    (cc : π.QuotientCC ρ) : ClosurePoints ρ R := by
  intro U sm F single p b
  let bounded (i : Index ρ) (u : U) (a : P) :=
    ∃ k, ∀ j x, π.proj x ≤ a → F u i j x → j < k
  have dense (i : Index ρ) (u : U) (a : P) : ∃ z ≤ a, bounded i u z := by
    let X (j : Index ρ) (x : R) := cone (π.proj x) ⊓ Value.const P (F u i j x)
    obtain ⟨z,l,k,h⟩ := cc a X (fun _ _ _ _ m => m.1) (by
      intro r _ j k ne x y m n t tx ty _
      exact ne (single _ _ _ _ _ _ m.2 n.2 ⟨t,tx,ty⟩))
    exact ⟨z,l,k,fun j x d m => h _ d j x ⟨le_cone.mp le_rfl,m⟩⟩
  let E (i : Index ρ) (a : P) := ∀ u, bounded i u a
  obtain ⟨s,anti,m⟩ := cl.sequence (π.proj p) E (by
    intro i a _
    refine Preparation.Batch.together reg cl sm a (bounded i) (fun u t _ => dense i u t) ?_
    rintro u t v l ⟨k,h⟩
    exact ⟨k,fun j x d => h j x (d.trans l)⟩)
  choose f hf using fun i u => (m i).2 u
  choose g hg using fun i => reg.strict_bound sm (f i)
  let _ := reg.no_max
  obtain ⟨b',bb'⟩ := exists_gt b
  obtain ⟨a,h,ba⟩ := (reg.closed_points g).isCofinal b'
  obtain ⟨q,d,k⟩ := π.lift p _ (m a).1
  refine ⟨q,d,a,bb'.trans_le ba,?_⟩
  intro u i l j r rq w
  have t := (π.mono rq).trans (k.trans (anti l.le))
  exact (hf i u j r t w).trans ((hg i u).trans (h i l))

def nextHit (c : Name ρ R) (i j : Index ρ) (x : R) :=
  i < j ∧ (c j).atCond x ∧ ∀ k, i < k → k < j → ((c k)ᶜ).atCond x

theorem hit_unique (c : Name ρ R) (i j k : Index ρ) (x y : R)
    (u : nextHit c i j x) (v : nextHit c i k y) (co : Compatible x y) : j = k := by
  obtain ⟨z,zx,zy⟩ := co
  rcases lt_trichotomy j k with l|l|l
  · exact (v.2.2 _ u.1 l z zy (Value.down _ zx u.2.1)).elim
  · exact l
  · exact (u.2.2 _ v.1 l z zx (Value.down _ zy v.2.1)).elim

theorem hit_dense (reg : RegularHeight ρ) (h : ClubAt c p) (l : q ≤ p) (i : Index ρ) :
    ∃ r ≤ q, ∃ j, nextHit c i j r := by
  let _ := reg.no_max
  obtain ⟨a,e⟩ := exists_gt i
  obtain ⟨s,g,j,m⟩ := (some_at ..).mp (h.1 a) q l
  let S := {k | i < k ∧ ∃ t ≤ q, (c k).atCond t}
  obtain ⟨k,⟨ik,r,d,w⟩,least⟩ := wellFounded_lt.has_min S ⟨j.val,e.trans_le j.property,s,g,m⟩
  exact ⟨r,d,k,ik,w,fun u iu uk t tr hit => least u ⟨iu,t,tr.trans d,hit⟩ uk⟩

theorem closed_hit (reg : RegularHeight ρ) (h : ClubAt c p) (l : q ≤ p) {a b : Index ρ}
    (gt : b < a) (closed : ∀ i < a, ∀ j r, r ≤ q → nextHit c i j r → j < a) :
    (c a).atCond q := by
  have app (i : Index ρ) (lt : i < a) : (⨆ j : Ioo i a, c j.val).atCond q := by
    apply (some_at ..).mpr
    intro s d
    obtain ⟨r,k,j,m⟩ := hit_dense reg h (d.trans l) i
    exact ⟨r,k,⟨j,m.1,closed i lt j r (k.trans d) m⟩,m.2.1⟩
  apply h.2 q l a _ app
  apply (some_at ..).mpr
  intro s d
  obtain ⟨r,k,j,m⟩ := (some_at ..).mp (app b gt) s d
  exact ⟨r,k,⟨j.val,j.property.2⟩,m⟩



theorem closure_of_chain (reg : RegularHeight ρ) (cc : ChainCondition ρ R) :
    ClosurePoints ρ R := by
  let π : Projection R Unit := {
    proj := fun _ => ()
    mono := fun _ _ _ => le_rfl
    lift := fun x _ _ => ⟨x,le_rfl,trivial⟩ }
  exact closure_points reg π (fun _ _ _ => ⟨(),fun _ => trivial⟩) (π.quotient reg cc)

theorem meet_clubs (reg : RegularHeight ρ) (cl : ClosurePoints ρ R)
    (h : ClubAt c p) (g : ClubAt d p) (b : Index ρ) :
    ∃ q ≤ p, ∃ a > b, (c a).atCond q ∧ (d a).atCond q := by
  let F (u : Bool) := nextHit (if u then c else d)
  obtain ⟨q,l,a,gt,m⟩ := cl Bool (mk_le_aleph0.trans_lt reg.unct) F
    (fun _ => hit_unique _) p b
  exact ⟨q,l,a,gt,closed_hit reg h l gt (m true),closed_hit reg g l gt (m false)⟩

def AllPoints (R : Type) [Preorder R] :=
  ∀ ρ : Cardinal.{0}, RegularHeight ρ → ClosurePoints ρ R

theorem all_points (π : Projection R P) (cl : ShortClosed ℵ₁ P)
    (rel : π.QuotientCC ℵ₁) (cc : ChainCondition (ℵ_ 2) R) : AllPoints R := by
  intro κ reg
  have le : ℵ₁ ≤ κ := succ_aleph0.ge.trans (Order.succ_le_iff.mpr reg.unct)
  rcases le.eq_or_lt with rfl|l
  · exact closure_points reg π cl rel
  · have big := Size.succ_one.ge.trans (Order.succ_le_iff.mpr l)
    exact closure_of_chain reg fun f => cc.many f (big.trans_eq (mk_ord_toType _).symm)

end Continuum.StationaryName
end
