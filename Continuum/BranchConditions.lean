import Continuum.CollectedPairs

/-! # Small support branch forcing on a named set of coordinates -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


variable {L : I → Levels P θ ρ} {C : I → Value P} {b : I} {τ : Cardinal.{0}}

/-- The indicated path imposes a constraint just on the part where the coordinate
is selected. The extra ordinal enables strictly increasing ranks in fusion. -/
structure Sprout (L : I → Levels P θ ρ) (C : I → Value P) where
  first : P
  rank : Index θ
  height : Index ρ
  support : Set I
  small : #support < θ
  top : I → Path P ρ
  valid : ∀ b ∈ support, Through first height (L b height) (top b)

namespace Sprout
variable {a c d : Sprout L C}

structure Ext (c a : Sprout L C) : Prop where
  first : c.first ≤ a.first
  rank : a.rank ≤ c.rank
  height : a.height ≤ c.height
  sub : a.support ⊆ c.support
  same : ∀ b ∈ a.support, ∀ q ≤ c.first, (C b).atCond q → Agree q a.height (a.top b) (c.top b)

instance : Preorder (Sprout L C) where
  le := Ext
  le_refl a := ⟨le_rfl,le_rfl,le_rfl,Subset.rfl,fun _ _ _ _ _ => .refl _ _ _⟩
  le_trans _ _ _ u v := ⟨u.first.trans v.first,v.rank.trans u.rank,v.height.trans u.height,
    v.sub.trans u.sub,fun b m q l n => (v.same b m q (l.trans u.first) n).trans
      ((u.same b (v.sub m) q l n).cut v.height)⟩

def move (a : Sprout L C) (p : P) (l : p ≤ a.first) : Sprout L C :=
  ⟨p,a.rank,a.height,a.support,a.small,a.top,fun b m => (a.valid b m).down l⟩

theorem move_le (a : Sprout L C) (p : P) (l : p ≤ a.first) : a.move p l ≤ a :=
  ⟨l,le_rfl,le_rfl,Subset.rfl,fun _ _ _ _ _ => .refl _ _ _⟩

def prior (L : I → Levels P θ ρ) (C : I → Value P) : Projection (Sprout L C) P where
  proj := first
  mono _ _ d := d.first
  lift x p l := ⟨_,x.move_le p l,le_rfl⟩

theorem restricts : Restricts (prior L C) :=
  fun x p l => ⟨_,x.move_le p l,rfl,fun _ k v => ⟨v,k.rank,k.height,k.sub,k.same⟩⟩

def ranked (L : I → Levels P θ ρ) (C : I → Value P) : Ranked (Sprout L C) P θ where
  toProjection := prior L C
  rank := rank
  mono_rank h := h.rank

theorem onto (inf : ℵ₀ ≤ θ) (gap : θ < ρ) : Function.Surjective (prior L C).proj := by
  obtain ⟨i⟩ := Index.nonempty inf
  obtain ⟨j⟩ := Index.nonempty (inf.trans gap.le)
  exact fun p => ⟨⟨p,i,j,∅,mk_lt_aleph0.trans_le inf,fun _ _ => ⊥,fun _ m => False.elim m⟩,rfl⟩

theorem grow (g : ∀ b, Tree (L b)) (reg : RegularHeight ρ) (inf : ℵ₀ ≤ θ) (x : Sprout L C)
    (l : x.height ≤ h) {S : Set I} (sz : #S < θ) (sub : x.support ⊆ S) :
    ∃ y ≤ x, y.first = x.first ∧ y.height = h ∧ y.support = S := by
  obtain ⟨o⟩ := Index.nonempty inf
  have ex (b) : ∃ z, Through x.first h (L b h) z ∧
      (b ∈ x.support → Agree x.first x.height (x.top b) z) := by
    by_cases m : b ∈ x.support
    · obtain ⟨z,t,e⟩ := (((g b).same x.first _ _ l _ le_rfl _).mp (x.valid b m)).extend
        ((g b).good _ _) reg inf l
      exact ⟨z,t,fun _ => e⟩
    exact ⟨_,.entry _ _ _ o,fun n => False.elim (m n)⟩
  choose Z valid e using ex
  exact ⟨⟨x.first,x.rank,h,S,sz,Z,fun b _ => valid b⟩,
    ⟨le_rfl,le_rfl,l,sub,fun b m _ k _ => (e b m).down k⟩,rfl,rfl,rfl⟩

end Sprout

end Continuum.Preparation.Batch.Grove
end
