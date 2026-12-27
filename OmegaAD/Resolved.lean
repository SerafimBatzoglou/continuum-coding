import OmegaAD.Scroll

noncomputable section
namespace OmegaAD.CS
open Continuum Value OmegaAD.Tree OmegaAD.Spec Set
variable {P : Type} [Preorder P] {p q : P} {a b d : I} {R : Rel P} {Γ : Scroll P}

structure Fixed (R : Rel P) (d : I) (p : P) (A : Ground) : Prop where
  agrees : ∀ {a b x y}, b ≤ d → (A.below a x b y ↔ (R a x b y).atCond p)
  back : ∀ {q a b x y}, b ≤ d → q ≤ p → (R a x b y).atCond q → A.below a x b y

theorem fixed (r : Read R d p) (n : (Rel.normal R).atCond p)
    (U : Ground) (h : nat 0 < d) : ∃ A, Fixed R d p A := by
  let S := segment r n
  exact ⟨S.graft U h,fun l => S.agrees U h l,fun l k y =>
    (S.agrees U h l).mpr (r.back n l k y)⟩

structure Resolved (Γ : Scroll P) (d : I) (p : P) where
  cell : I → Leaf
  correct : ∀ a ≤ d, Γ.Row a p (cell a)

theorem resolved (m : ∀ a ≤ d, ∃ u, Γ.Row a p u) : Nonempty (Resolved Γ d p) := by
  have all (a : I) : ∃ u, a ≤ d → Γ.Row a p u := by
    by_cases k : a ≤ d
    · obtain ⟨u,h⟩ := m a k
      exact ⟨u,fun _ => h⟩
    exact ⟨⟨∅,countable_empty⟩,fun l => (k l).elim⟩
  choose f hf using all
  exact ⟨f,hf⟩

namespace Resolved
variable {A : Ground} (V : Resolved Γ d p)

theorem value {u} (l : a ≤ d) (k : q ≤ p) (h : Γ.Row a q u) : u = V.cell a :=
  (Γ.row a).single q _ _ h (Value.down _ k (V.correct a l))

def fragment (t : Fixed R d p A) (c : Γ.Good R p) (early : Γ.start ≤ d) :
    Fragment A d where
  start := Γ.start
  le := early
  dim := Γ.dim
  pos := c.pos
  family a := (V.cell a).val
  blank a k := (c.valid _ le_rfl _ _ (V.correct a (k.le.trans early))).blank k
  small a _ := (V.cell a).property
  live a g l := (c.valid _ le_rfl _ _ (V.correct a l)).live g
  disperses a l := (c.valid _ le_rfl _ _ (V.correct a l)).disperses
  shape a l := (c.valid _ le_rfl _ _ (V.correct a l)).shape
  coherent := by
    intro a b g x l
    rcases x.eq_or_lt with rfl|x
    · have e : back A a a = id := by
        funext w
        rw [back,show A.anc a a = id from funext (A.anc_self _)]
        rfl
      simp [e]
    exact c.coherent _ le_rfl a b g x _ _ (V.correct _ (x.le.trans l)) (V.correct _ l)
      (A.anc a b) (fun i => (t.agrees l).mp
        (A.pred_below x (Segment.label ((Pattern.zero_le _).trans_lt x) i)))

end Resolved

namespace Sheet
variable (x : Sheet P)

structure Ready (R : Rel P) (p : P) : Prop where
  strict : ∀ q ≤ p, ∀ a i b j, b ≤ x.ht → (R a i b j).atCond q → x.pay a i < x.pay b j
  good : ∀ Γ ∈ x.book, Γ.Good R p
  early : ∀ Γ ∈ x.book, Γ.start ≤ x.ht
  honors : ∀ q ≤ p, ∀ Γ ∈ x.book, ∀ u, Γ.Row x.ht q u →
    ∀ H ∈ u.val, Fulfills H (x.pay x.ht)

theorem Ready.down {x : Sheet P} (h : x.Ready R p) (k : q ≤ p) : x.Ready R q :=
  ⟨fun _ l => h.strict _ (l.trans k),fun _ m => (h.good _ m).down k,h.early,
    fun _ l => h.honors _ (l.trans k)⟩

theorem resolve (h : Quiet P) (d : I) (p : P) :
    ∃ q ≤ p, Nonempty (∀ Γ : x.book, Resolved Γ.val d q) := by
  let _ := x.few.to_subtype
  let _ : Countable (Iio (inc d)) := mu_initial _
  obtain ⟨q,k,g,e⟩ := names h (fun t : x.book × Iio (inc d) => t.1.val.row t.2.val) p
  exact ⟨q,k,⟨fun Γ => Classical.choice (resolved (fun a l =>
    ⟨_,e (Γ,⟨a,Pattern.below_inc.mpr l⟩)⟩))⟩⟩

end Sheet
end OmegaAD.CS
