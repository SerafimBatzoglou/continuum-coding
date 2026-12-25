module

public import Continuum.BooleanEnumeration
public import Continuum.BooleanCopies

/-! # The predense rows give Boolean names for an entire monochromatic copy -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest
open SmallName Value Set Test

variable {P : Type} [Preorder P] {V : Type}

open Exclusion Tags
variable {I A : Type} {j : Mu} {d : I → Mu × Mu} {q : I → P} {L : Triples I}

/-- A Boolean-valued embedding into one fixed color class. -/
def CopyAt (pat : Triples A) (edge : I → I → I → Value P)
    (color : I → Mu → Value P) (p : P) : Prop :=
  ∃ (v : Mu) (f : A → I → Value P), (∀ b, (⨆ i, f b i).atCond p) ∧
    (∀ b i, ∀ r ≤ p, (f b i).atCond r → (color i v).atCond r) ∧
    (∀ a b i k, ∀ r ≤ p, (f a i).atCond r → (f b k).atCond r → (a = b ↔ i = k)) ∧
    ∀ a b c i k l, ∀ r ≤ p, pat a b c →
      (f a i).atCond r → (f b k).atCond r → (f c l).atCond r → (edge i k l).atCond r

def row (s : Schedule j L d q) (b : Slot j) (i : I) :=
  close fun p => ∃ n, s.Y (b,n) = i ∧ s.Select b n p

theorem row_total (s : Schedule j L d q) {p : P} (hp : p ≤ s.base) (b : Slot j) :
    (⨆ i, row s b i).atCond p := by
  apply (some_at ..).mpr
  intro t tp
  obtain ⟨r,rt,n,h⟩ := s.dense b t (tp.trans hp)
  exact ⟨r,rt,s.Y (b,n),fun u ur => ⟨u,le_rfl,n,rfl,h.mono ur⟩⟩

theorem row_inj (s : Schedule j L d q) {p : P} {a b : Slot j} {i k : I}
    (ai : (row s a i).atCond p) (bk : (row s b k).atCond p) : a = b ↔ i = k := by
  obtain ⟨r,rp,n,rfl,h⟩ := ai p le_rfl
  obtain ⟨u,ur,m,rfl,g⟩ := bk r rp
  constructor
  · rintro rfl
    rw [(h.mono ur).unique g]
  · exact fun e => congrArg Prod.fst (s.Y.injective e)

theorem row_copy (s : Schedule j L d q) {p : P} (hp : p ≤ s.base)
    {color : I → Mu → Value P} (dec : ∀ i, (color i (d i).1).atCond (q i))
    {edge : I → I → I → Value P} (low : ∀ i k l, L i k l → ∀ r, (edge i k l).atCond r) :
    CopyAt (Presentation.K (rep j)) edge color p := by
  refine ⟨s.value.1,row s,row_total s hp,?_,fun _ _ _ _ _ _ => row_inj s,?_⟩
  · intro b i r _ h
    apply Value.regular
    intro t tr
    obtain ⟨u,ut,n,rfl,sel⟩ := h t tr
    exact ⟨u,ut,by rw [← s.same b n]; exact Value.down _ sel.1 (dec _)⟩
  · intro a b w i k l r _ e ha hb hc
    obtain ⟨_,_,n,rfl,_⟩ := ha r le_rfl
    obtain ⟨_,_,m,rfl,_⟩ := hb r le_rfl
    obtain ⟨_,_,t,rfl,_⟩ := hc r le_rfl
    exact low _ _ _ (s.cross _ _ _ e n m t) r

end Continuum.BooleanTest
end
