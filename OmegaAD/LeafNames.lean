import OmegaAD.Coverage

/-! A countable level of a new promise can be presented by an
arbitrary countable list of subsets of the countable words, with
a Boolean mask of the live indices. Extract its mixed label. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Value Cardinal Set Neutral.Long OmegaAD.Spec
variable {P U : Type} [Preorder P] {p q : P}

structure Listed (P : Type) [Preorder P] where
  on : ℕ → Value P
  row : ℕ → Word ℕ → Value P

namespace Listed
variable (f : Listed P)

def agrees (u : Leaf) (p : P) :=
  ∃ B : Set ℕ, ∃ g : ℕ → Req ℕ, g '' B = u.val ∧ ∀ q ≤ p, ∀ n,
    ((f.on n).atCond q ↔ n ∈ B) ∧ ∀ x, (f.row n x).atCond q ↔ x ∈ g n

theorem total (h : Quiet P) (p : P) : ∃ q ≤ p, ∃ u, f.agrees u q := by
  obtain ⟨r,k,g,a⟩ := decideRows h f.row p
  obtain ⟨q,l,v⟩ := values h f.on r
  let B : Set ℕ := {n | (f.on n).atCond q}
  refine ⟨q,l.trans k,⟨_,(to_countable B).image g⟩,B,g,rfl,?_⟩
  intro s m n
  exact ⟨⟨fun w => (v n).resolve_right (fun no => no s m w),Value.down _ m⟩,
    fun x => a n x s (m.trans l)⟩

theorem unique {u v : Leaf} (a : f.agrees u p) (b : f.agrees v q) (l : q ≤ p) :
    u = v := by
  obtain ⟨S,g,e,m⟩ := a
  obtain ⟨T,j,t,n⟩ := b
  have st : S = T := Set.ext fun i => ((m q l i).1.symm.trans (n q le_rfl i).1)
  have gj : g = j := funext fun i => Set.ext fun x =>
    ((m q l i).2 x).symm.trans ((n q le_rfl i).2 x)
  exact Subtype.ext (e.symm.trans (by rw [st,gj,t]))

def mix (h : Quiet P) : Mix.Name P Leaf where
  val u := close (f.agrees u)
  single p u v a b := by
    obtain ⟨q,l,t⟩ := a p le_rfl
    obtain ⟨r,k,m⟩ := b q l
    exact f.unique t m k
  total p := by
    obtain ⟨q,l,u,B,g,e,t⟩ := f.total h p
    exact ⟨q,l,u,fun r k => ⟨r,le_rfl,B,g,e,fun z j => t z (j.trans k)⟩⟩

theorem evaluated (h : Quiet P) (u : Leaf) (p : P) :
    ((f.mix h).val u).atCond p ↔ ∀ q ≤ p, ∃ r ≤ q, f.agrees u r := Iff.rfl

end Listed
end OmegaAD.CS
