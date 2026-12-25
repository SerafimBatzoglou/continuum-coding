import Continuum.ProjectedWidth

/-! # No first branch through a taller named tree after a smaller chain condition -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points)
variable {i m : ℕ} {θ : Cardinal.{0}} {P R I S : Type} [Preorder P] [Preorder R] [Preorder S]
    {A : Arithmetic θ (base i)} {Z : I → Stem (base i) → Value P}
    {p : P} {N : Stem (base i) → Value P} {π : Projection R P} {C : I → Value R}

namespace BranchLift
variable {τ : Cardinal.{0}} {r : R}

theorem first_branch (b : Through (lifted π (relation A N)) r) (reg : RegularHeight τ)
    (cl : ShortClosed τ P) (lt : τ < base i)
    (points : StationaryName.ClosurePoints (base i) P) (cc : π.QuotientCC τ)
    (no : ∀ q ≤ π.proj r, ¬ Nonempty (Through (relation A N) q)) : False := by
  obtain ⟨F,e,p,l,h,bd⟩ := intervals b reg cl lt points no
  obtain ⟨q,k,sm⟩ := few b reg cl cc p h
  let D (j : Index τ) (v : P) := ∃ a : (F j).row.dom, v ≤ a.val
  obtain ⟨s,anti,hits⟩ := cl.sequence q D (by
    intro j u d
    obtain ⟨v,a,z,m,w⟩ := (F j).row.pred u (d.trans (k.trans l))
    exact ⟨z,m,⟨v,a⟩,w⟩)
  choose a ha using fun j => (hits j).2
  let d (j) := (F j).val (a j)
  have link (j k) (u : j < k) : (d j).2 < (d k).1 :=
    e _ _ u _ _ ⟨_,(anti u.le).trans (ha j),ha k⟩
  let S := {s | Possible b h q s}
  have pair (j) : ∃ v : S × S, Diverge (d j) v.1.val v.2.val := by
    have le := (hits j).1
    have at_s : Witness b (d j) (s j) := by
      obtain ⟨u,x,y,v,w,z,k,t⟩ := (F j).ok (a j)
      exact ⟨u,x,y,v,w,(ha j).trans z,(ha j).trans k,t⟩
    obtain ⟨x,y,m,n,g⟩ := raise_node b at_s
      (bd _ _ ⟨_,ha j,le.trans k⟩)
    have wide {x} (m : Possible b h (s j) x) : x ∈ S := by
      obtain ⟨u,y,w,v,t,f⟩ := m
      exact ⟨u,y,w,v,t.trans le,f⟩
    exact ⟨(⟨x,wide m⟩,⟨y,wide n⟩),g⟩
  choose f good using pair
  have strict (j k) (l : j < k) (g : f j = f k) : False :=
    incompatible_intervals (link j k l) (good j) (by rw [g]; exact good k)
  have inj : Function.Injective f := by
    intro j k g
    rcases lt_trichotomy j k with u|u|u
    · exact (strict _ _ u g).elim
    · exact u
    · exact (strict _ _ u g.symm).elim
  have big := (mk_ord_toType τ).ge.trans (mk_le_of_injective inj)
  rw [mk_prod,lift_id] at big
  exact (mul_lt_of_lt reg.unct.le sm sm).not_ge big

theorem stable (π : Projection R P) (reg : RegularHeight τ)
    (cl : ShortClosed τ P) (lt : τ < base i)
    (points : StationaryName.ClosurePoints (base i) P) (cc : π.QuotientCC τ)
    (A : Arithmetic θ (base i)) (N : Stem (base i) → Value P) :
    pathValue (relation A (fun s => pull π (N s))) = pull π (pathValue (relation A N)) := by
  have eq : relation A (fun s => pull π (N s)) = lifted π (relation A N) := by
    funext k u v
    exact relation_lift π A N k u v
  rw [eq]
  apply Value.ext
  intro r
  constructor
  · intro m p l
    obtain ⟨x,d,e⟩ := π.lift r p l
    obtain ⟨y,k,⟨b⟩⟩ := m x d
    by_contra bad
    exact first_branch b reg cl lt points cc (fun q g m => bad ⟨q,
      (g.trans ((π.mono k).trans e)),m⟩)
  · intro m x l
    obtain ⟨p,d,⟨b⟩⟩ := m _ (π.mono l)
    obtain ⟨y,e,g⟩ := π.lift _ _ d
    exact ⟨y,e,⟨up π b g⟩⟩

end BranchLift

end Continuum.Preparation
end
