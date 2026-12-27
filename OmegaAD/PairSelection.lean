import OmegaAD.Avoid

/-! The finite petal selection lemma for a tree given by Boolean values.
The order may be empty off an active region. -/
noncomputable section
namespace OmegaAD.Selection
open Continuum Value Set Cardinal Tree
abbrev Node := I × ℕ

variable {P X : Type} [Preorder P] {p q : P}
    {ρ : X → I} {g : X → P} {T : Rel P}

def edge (T : Rel P) (x y : Node) := T x.1 x.2 y.1 y.2

structure Sparse (T : Rel P) : Prop where
  typed : ∀ {p a x b y}, (T a x b y).atCond p → a < b ∧ Label a x ∧ Label b y
  linear : ∀ {p a x b y c z}, a < b → (T a x c z).atCond p → (T b y c z).atCond p →
    (T a x b y).atCond p
  noChain : ∀ p, ∀ D : I → ℕ → P → Prop, Persistent D →
    (∀ a x q, D a x q → Label a x) → High D p →
    (∀ q ≤ p, ∀ a b, a < b → ∀ x y, D a x q → D b y q → (T a x b y).atCond q) → False

namespace FilterBase
variable (B : FilterBase ρ g p) (h : Sparse T)
include h B

theorem no_high (k : q ≤ p) (v : X → Node) :
    ¬High (fun a x r => B.Big r (fun i => edge T (a,x) (v i))) q := by
  let D := fun a x r => r ≤ q ∧ B.Big r (fun i => edge T (a,x) (v i))
  intro u
  apply h.noChain q D
  · exact fun _ _ _ _ l x => ⟨l.trans x.1,B.down x.2 l⟩
  · intro a x r t
    obtain ⟨_,_,_,_,_,hit⟩ := B.pick (t.1.trans k) t.2 a
    exact (h.typed hit).2.1
  · intro s j a
    obtain ⟨r,l,b,m,y,w⟩ := u s j a
    exact ⟨r,l,b,m,y,l.trans j,w⟩
  · intro s j a b ab x y m n
    apply Value.regular
    intro t l
    obtain ⟨_,_,r,d,_,e⟩ := B.pick (l.trans (j.trans k))
      (B.down (B.inter m.2 n.2) l) b
    exact ⟨r,d,h.linear ab e.1 e.2⟩

theorem avoid_large {Y : Type} [Fintype Y] (v : X → Y → Node) :
    ∃ q ≤ p, ∃ b, ∀ a > b, ∀ x j, ∀ r ≤ q, ¬B.Big r (fun i => edge T (a,x) (v i j)) := by
  classical
  have step (s : Finset Y) :
      ∃ q ≤ p, ∃ b, ∀ a > b, ∀ x, ∀ j ∈ s, ∀ r ≤ q,
        ¬B.Big r (fun i => edge T (a,x) (v i j)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨p,le_rfl,nat 0,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨q,l,b,m⟩ := ih
      have no := B.no_high h l (fun i => v i j)
      unfold High at no
      push Not at no
      obtain ⟨r,k,c,t⟩ := no
      refine ⟨r,k.trans l,max b c,?_⟩
      intro a e x i hi u g
      rcases Finset.mem_insert.mp hi with rfl|w
      · exact t u g a (max_lt_iff.mp e).2 x
      · exact m a (max_lt_iff.mp e).1 x i w u (g.trans k)
  obtain ⟨q,l,b,m⟩ := step Finset.univ
  exact ⟨q,l,b,fun a e x j => m a e x j (Finset.mem_univ _)⟩
end FilterBase

theorem pick_pair {Y : Type} [Fintype Y] (h : Sparse T) (cc : ChainCondition ℵ₁ P)
    (g : X → P) (v : X → Y → Node)
    (unb : ∀ a, ∃ i, a < ρ i) (low : ∀ i j, ρ i ≤ (v i j).1) :
    ∃ i k, i ≠ k ∧ ∃ r ≤ g i, r ≤ g k ∧ ∀ x y,
      ((edge T (v i x) (v k y))ᶜ).atCond r ∧ ((edge T (v k y) (v i x))ᶜ).atCond r := by
  obtain ⟨p,w⟩ := cluster cc unb g
  obtain ⟨B⟩ := maximal_exists w
  obtain ⟨q,l,a,m⟩ := B.avoid_large h v
  obtain ⟨i,e,s,d,z,_⟩ := w q l a
  obtain ⟨b,hb⟩ := smallBound (X := Y) (mk_le_aleph0.trans_lt aleph0_lt_aleph_one)
    (fun j => (v i j).1)
  let f (xy : Y × Y) (k : X) := edge T (v i xy.1) (v k xy.2)
  obtain ⟨k,u,r,g₁,g₂,t⟩ := B.late f (d.trans l)
    (fun xy _ g => m _ (e.trans_le (low i xy.1)) _ xy.2 _ (g.trans d)) (max b (ρ i))
  refine ⟨i,k,fun he => ((max_lt_iff.mp u).2.ne (congrArg ρ he)),r,g₁.trans z,g₂,?_⟩
  intro x y
  exact ⟨t (x,y),fun _ _ v' => (h.typed v').1.not_ge
    (((hb x).trans (max_lt_iff.mp u).1).trans_le (low k y)).le⟩

end OmegaAD.Selection
