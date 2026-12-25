import Continuum.FiniteTraces

/-! # Tree comparisons on the assigned natural numbers recover the actual stem order -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points mono strict)
open FiniteHeight.Tower (inf regular)
open Iteration.Prescribe (compose)
variable {P R E : Type} [Preorder P] [Preorder R] {m : ℕ}
open Iteration (Label Point NumberedName TreeInput firstLevel height BijectionAt)
open Stem
variable {G : Arithmetic (base 0) (base 1)} {N : Stem (base 1) → Value P}
    {π : Projection R P} {x y : Point} {s t : Stem (base 1)} {p : P}
open Iteration.Prescribe (LabelsAt FinitePart Combined extension_min extension_refl)
namespace Bottom
variable {I J V X : Type} {L : LabelsAt P V} {Z : J → Stem (base 1) → Value P}
    {pick : I × Bool ↪ J}

def liftTree (π : Projection R P) (T : Iteration.Tree P) : Iteration.Tree R where
  rel a b := pull π (T.rel a b)
  refl r x := T.refl _ x
  trans := T.trans
  unique := T.unique
  linear := T.linear
  normal r x γ l := by
    obtain ⟨p,k,n,m⟩ := T.normal (π.proj r) x γ l
    obtain ⟨t,d,e⟩ := π.lift r p k
    exact ⟨t,d,n,Value.down (T.rel _ _) e m⟩
  previous r x γ l := by
    obtain ⟨p,k,n,m⟩ := T.previous (π.proj r) x γ l
    obtain ⟨t,d,e⟩ := π.lift r p k
    exact ⟨t,d,n,Value.down (T.rel _ _) e m⟩

def trees (t : TreesAt G Z) (L : LabelsAt P V) (X : Type) (pick : I × Bool ↪ J) :
    Iteration.Trees (Base L X) I :=
  fun i b => liftTree (head L X) (input (t.displayed (pick (i,b)))).number.numbered

variable {d : Displayed G N}

def Marks (d : Displayed G N) (x : Point) (s : Stem (base 1)) (p : P) :=
  ((input d).number.node x (G.code s)).atCond p

theorem Marks.down (a : Marks d x s p) {q : P} (l : q ≤ p) : Marks d x s q :=
  Value.down _ l a

theorem Marks.valid (a : Marks d x s p) : (N s).atCond p ∧ s.ht = height x.1 := by
  have m := (input d).number.valid _ _ _ _ a
  obtain ⟨u,v,l,e⟩ := (level_at G (N := N)).mp m
  obtain rfl := G.code.injective e
  exact ⟨v,l⟩

theorem Marks.below (a : Marks d x s p) (b : Marks d y t p) :
    (input d).number.Below p (G.code s) (G.code t) ↔ s ≤ t := by
  constructor
  · rintro (h|h)
    · exact (G.code.injective h).le
    obtain ⟨v,w,_,_,e,f,_,k⟩ := (pred_at G (N := N)).mp h
    obtain rfl := G.code.injective e
    obtain rfl := G.code.injective f
    exact k
  · intro l
    rcases l.1.eq_or_lt with e|e
    · exact Or.inl (congrArg G.code (same ⟨_,le_rfl,l⟩ e.symm))
    · exact Or.inr ((pred_at G (N := N)).mpr ⟨_,_,b.valid.1,a.valid.1,rfl,rfl,e,l⟩)

theorem Marks.compare (a : Marks d x s p) (b : Marks d y t p) :
    ((input d).number.rel x y).atCond p ↔ s ≤ t := by
  constructor
  · intro h
    obtain ⟨q,k,u,v,m,n,e⟩ := h p le_rfl
    obtain rfl := (input d).number.same m (a.down k)
    obtain rfl := (input d).number.same n (b.down k)
    exact ((a.down k).below (b.down k)).mp e
  · exact fun h => (input d).number.known a b ((a.below b).mpr h)

theorem decide (d : Displayed G N) (x : Point) (p : P) :
    ∃ q ≤ p, ∃ s, Marks d x s q := by
  obtain ⟨q,l,y,m⟩ := (input d).number.decide x p
  obtain ⟨s,_,_,rfl⟩ := (level_at G (N := N)).mp ((input d).number.valid _ _ _ _ m)
  exact ⟨q,l,s,m⟩

end Bottom
end Continuum.Preparation
end
