import Continuum.CompositePositive
import Continuum.RelativeLevels

/-! # The simultaneous level product including the first forcing -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

open BooleanTest Test
variable {B : Set Mu} {z w : V → Mu → Mu}

open Preparation Exclusion
variable {X Y : Type} [Preorder R] {π : Projection R P}
variable {L : LabelsAt P V}

abbrev Raw (V X Y : Type) := Level (fun _ : Set V => ∅) X Y
abbrev Whole (L : LabelsAt P V) (X Y : Type) :=
  (Combined L × Cohen X Bool) × Cohen Y ℕ

namespace Whole

def head (L : LabelsAt P V) (X Y : Type) : Projection (Whole L X Y) P where
  proj s := s.1.1.first
  mono _ _ h := h.1.1.1
  lift s p l := ⟨((⟨p,s.1.1.part⟩,s.1.2),s.2),⟨⟨⟨l,extension_refl _ _⟩,le_rfl⟩,le_rfl⟩,le_rfl⟩

def flat (s : Whole L X Y) : Raw V X Y := ((s.1.1.part,s.1.2),s.2)

def atBase (L : LabelsAt P V) (p : P) (s : Raw V X Y) : Whole L X Y :=
  ((⟨p,s.1.1⟩,s.1.2),s.2)

theorem below {u v : Raw V X Y} (l : p ≤ q) (d : u ≤ v) :
    atBase L p u ≤ atBase L q v :=
  ⟨⟨⟨l,extension_min d.1.1 p⟩,d.1.2⟩,d.2⟩

theorem raw_cc : ChainCondition ℵ₁ (Raw V X Y) := ChainCondition.ccc_iff.mpr Level.ccc

theorem cc (L : LabelsAt P V) (kn : PairKnaster (ℵ_ 2) P) :
    ChainCondition (ℵ_ 2) (Whole L X Y) := by
  have c : ChainCondition (ℵ_ 2) (Raw V X Y) := fun f => raw_cc.many f
    (Size.aleph12.trans_eq (mk_ord_toType _).symm)
  intro f
  obtain ⟨i,j,d,a,b,e⟩ := kn.product_cc c (fun i => ((f i).1.1.first,flat (f i)))
  exact ⟨i,j,d,atBase L a.1 a.2,below b.1 b.2,below e.1 e.2⟩

theorem quotient (L : LabelsAt P V) (cl : ShortClosed ℵ₁ P) : (head L X Y).QuotientCC ℵ₁ := by
  have c : PreservesCC ℵ₁ P (Raw V X Y) := PreservesCC.closed regular_mu cl raw_cc
  intro p F valid bad
  let H (i : Mu) (y : Raw V X Y) := ⨆ a : P, F i (atBase L a y)
  have anti : ∀ q ≤ p, ∀ i j, i ≠ j → ∀ x y, (H i x).atCond q → (H j y).atCond q →
      Incompatible x y := by
    rintro q l i j ne x y g h ⟨z,u,v⟩
    obtain ⟨r,k,a,m⟩ := (some_at ..).mp g q le_rfl
    obtain ⟨s,d,b,n⟩ := (some_at ..).mp h r k
    obtain ⟨t,e,f⟩ := valid r (k.trans l) i _ m s d
    obtain ⟨o,w,g⟩ := valid s (d.trans (k.trans l)) j _ n t e
    have os := w.trans e
    have or' := os.trans d
    apply bad o (or'.trans (k.trans l)) i j ne (atBase L a x) (atBase L b y)
      (Value.down _ or' m) (Value.down _ os n) (atBase L o z) (below (w.trans f) u) (below g v)
    exact le_cone.mp le_rfl
  obtain ⟨q,l,a,u⟩ := c p H anti
  exact ⟨q,l,a,fun r k i x h => u r k i (flat x) (Game.pick_at x.1.1.first h)⟩

end Whole



def readsRaw (L : LabelsAt P V) (u : Recipe (Raw V X Y)) : Real (Whole L X Y) :=
  fun m k => Value.close fun r => ∃ v, (Cantor.pair m k,v) ∈ u ∧
    r ≤ Whole.atBase L r.1.1.first v

theorem readLocal {u : Recipe (Whole L X Y)}
    (fixed : ∀ n r, (n,r) ∈ u → p ≤ r.1.1.first) :
    EqualReal (Whole.head L X Y) p (interpreted u) (readsRaw L (Recipe.move Whole.flat u)) := by
  intro m k r l
  rw [interpreted,some_at]
  constructor
  · intro h s d
    obtain ⟨b,e,v,g⟩ := h s d
    obtain ⟨t,a,f⟩ := g b le_rfl
    exact ⟨t,a.trans e,Whole.flat v.val,⟨(_,v.val),v.property,rfl⟩,
      ⟨⟨⟨le_rfl,f.1.1.2⟩,f.1.2⟩,f.2⟩⟩
  · intro h s d
    obtain ⟨b,e,_,⟨⟨n,v⟩,g,eq⟩,f⟩ := h s d
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have j : b.1.1.first ≤ v.1.1.first :=
      ((e.trans d).1.1.1.trans l).trans (fixed _ _ g)
    have w : b ≤ v := ⟨⟨⟨j,f.1.1.2⟩,f.1.2⟩,f.2⟩
    exact ⟨b,e,⟨v,g⟩,fun _ a => ⟨_,le_rfl,a.trans w⟩⟩

theorem describe (cl : ShortClosed ℵ₁ P)
    (rel : π.QuotientCC ℵ₁) (e : EventualMaps (Whole L X Y) R)
    (fix : ∀ γ a, e.read γ (pull (Whole.head L X Y) (cone a)) = pull π (cone a))
    (x : Real R) (p : P) :
    ∃ q ≤ p, ∃ γ : Mu, ∀ δ ≥ γ, ∃ u : Recipe (Raw V X Y), u.Countable ∧
      ∃ r ≤ q, EqualReal π r x (Map.real (e.read δ) (readsRaw L u)) := by
  obtain ⟨q,l,γ,h⟩ := relative_reading cl rel e x p
  refine ⟨q,l,γ,fun δ d => ?_⟩
  obtain ⟨y,g⟩ := h δ d
  obtain ⟨r,k,u,sm,f,w⟩ := local_nice cl (Whole.quotient L cl) y q
  refine ⟨Recipe.move Whole.flat u,sm.image _,r,k,?_⟩
  intro m n a v
  have j := (w.equal m n).lift (fix δ)
  have t := (readLocal f m n).lift (fix δ)
  exact (g m n a (v.trans k)).trans ((j _ v).trans (t _ v))

end Continuum.Iteration.Prescribe
end
