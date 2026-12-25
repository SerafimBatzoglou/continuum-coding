import Continuum.FrequentNames

/-! # A named unbounded linked subsequence by recursion on countable ordinals -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName Limits
open BooleanTest.Game (pick_at left_at right_at)

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

variable [Preorder R]

def greedy (f : Mu → R → Value P) (S : Set R) : Mu → Value P :=
  wellFounded_lt.fix (C := fun _ : Mu => Value P) fun i prev =>
    ⨆ x : S, f i x.val ⊓
      ⨅ j : Iio i, (prev _ j.property ⊓
        ⨆ y : S, f j.val y.val ⊓ Value.const P (¬ Compatible x.val y.val))ᶜ

theorem greedy_eq (i : Mu) :
    greedy f S i =
      ⨆ x : S, f i x.val ⊓
        ⨅ j : Iio i, (greedy f S j.val ⊓
          ⨆ y : S, f j.val y.val ⊓ Value.const P (¬ Compatible x.val y.val))ᶜ :=
  WellFounded.fix_eq _ _ _

theorem greedy_pair (h : (sequence f).atCond p) (l : q ≤ p) {i j : Mu}
    (ij : j < i) {x y : R} (a : (greedy f S i).atCond q) (b : (greedy f S j).atCond q)
    (u : (f i x).atCond q) (v : (f j y).atCond q) : Compatible x y := by
  simp only [Limits.sequence,inf_at,all_at,imp_at,and_imp] at h
  rw [greedy_eq] at a b
  obtain ⟨r,k,o,c,t⟩ := (some_at ..).mp a q le_rfl
  obtain ⟨s,d,z,e,w⟩ := (some_at ..).mp b r k
  have xo : x = o.val := h.2 _ _ _ r (k.trans l) (Value.down _ k u) c
  have yz : y = z.val := h.2 _ _ _ s (d.trans (k.trans l)) (Value.down _ (d.trans k) v) e
  rw [xo,yz]
  by_contra bad
  apply (all_at ..).mp t ⟨j,ij⟩ s d
  refine ⟨?_,pick_at z ⟨e,bad⟩⟩
  change (greedy f S j).atCond s
  rw [greedy_eq]
  exact pick_at z ⟨e,w⟩

def Escapes (f : Mu → R → Value P) (S : Set R) (p : P) :=
  ∀ a : Mu, ∀ q ≤ p, ∀ u : Set R, u.Countable → ∃ r ≤ q, ∃ i ≥ a, ∃ x ∈ S,
    (f i x).atCond r ∧ ∀ y ∈ u, y ∈ S → Compatible x y

theorem greedy_linked (cl : Captures P) (h : (sequence f).atCond p)
    (esc : Escapes f S p) : (linked f (greedy f S)).atCond p := by
  have single (i : Mu) (x y : R) (q : P) (l : q ≤ p)
      (a : (f i x).atCond q) (b : (f i y).atCond q) : x = y :=
    (imp_at ..).mp ((all_at ..).mp ((all_at ..).mp ((all_at ..).mp h.2 i) x) y) q l ⟨a,b⟩
  simp only [linked,inf_at,all_at,imp_at,and_imp]
  constructor
  · intro a
    apply Value.regular
    intro q l
    by_contra! bad
    obtain ⟨t,k,u,sm,g⟩ := covered_before cl a (Value.down _ l h)
    obtain ⟨r,v,i,m,x,d,e,c⟩ := esc a t (k.trans l) u sm
    apply bad r (v.trans k)
    apply pick_at (⟨i,m⟩ : Ici a)
    change (greedy f S i).atCond r
    rw [greedy_eq]
    refine pick_at (⟨x,d⟩ : S) ⟨e,(all_at ..).mpr fun j s b z => ?_⟩
    rcases lt_or_ge j.val a with lt|ge
    · obtain ⟨w,o,y,t',no⟩ := (some_at ..).mp z.2 s le_rfl
      exact no (c y.val (g j.val lt w (o.trans (b.trans v)) y.val t') y.property)
    · exact bad s (b.trans (v.trans k)) (pick_at (⟨j.val,ge⟩ : Ici a) z.1)
  · intro i j x y q l a b c d
    rcases lt_trichotomy i j with u|u|u
    · exact (greedy_pair h l u b a d c).imp fun _ g => g.symm
    · subst j
      obtain rfl := single i x y q l c d
      exact ⟨x,le_rfl,le_rfl⟩
    · exact greedy_pair h l u a b c d

end Continuum.Iteration.Prescribe
end
