import Continuum.RelativePreservation

/-! # The generic reals read the actual first-stage labels on the composite order -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName Limits
open BooleanTest.Game (pick_at left_at right_at)

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

variable {L : LabelsAt P V}

namespace Combined
open BooleanTest
variable {a b : Combined L}

def real (L : LabelsAt P V) (x : V) : Real (Combined L) := fun m k =>
  Value.close fun q => q.part.bit x (Cantor.pair m k)

theorem bit {x : V} {n : ℕ} (l : b ≤ a) (g : a.part.bit x n) : b.part.bit x n :=
  Q.keeps (L := known L b.first) (p := retype _ a.part) (q := retype _ b.part) l.2 g

theorem holds {x : V} {m k : ℕ} (h : a.part.bit x (Cantor.pair m k)) :
    (real L x m k).atCond a := fun b l => ⟨b,le_rfl,bit l h⟩

theorem together {x y z : V} {m k : ℕ}
    (h : (real L x m k ⊓ (real L y m k ⊓ real L z m k)).atCond a) :
    ∃ b ≤ a, b.part.Hit {x,y,z} (Cantor.pair m k) := by
  obtain ⟨r,d,u⟩ := h.1 a le_rfl
  obtain ⟨s,e,v⟩ := h.2.1 r d
  obtain ⟨t,f,w⟩ := h.2.2 s (e.trans d)
  refine ⟨t,f.trans (e.trans d),?_⟩
  intro j hj
  simp only [mem_insert_iff,mem_singleton_iff] at hj
  rcases hj with rfl|rfl|rfl
  · exact bit (f.trans e) u
  · exact bit f v
  · exact w

theorem column (L : LabelsAt P V) (x y z : V) (hd : Distinct x y z) (m : ℕ) :
    columns (real L x) (real L y) (real L z) m =
      pull (prior L) (L {x,y,z} m) := by
  let U : Set V := {x,y,z}
  have size : U.ncard = 3 := ncard_eq_three.mpr ⟨x,y,z,hd.1,hd.2.1,hd.2.2,rfl⟩
  apply Value.ext
  intro a
  rw [columns,all_at]
  constructor
  · intro h
    apply Value.regular
    intro b d
    obtain ⟨q,l,sub,_⟩ := Q.pad b.part U (by simp [U]) 0
    let c : Combined L := ⟨b.first,q⟩
    have cb : c ≤ b := ⟨le_rfl,extension_min l _⟩
    obtain ⟨r,u,k,g⟩ := (some_at ..).mp (h q.len) c (cb.trans d)
    obtain ⟨t,v,hit⟩ := together g
    have e : retype (known L t.first) t.part ≤ retype (known L t.first) q :=
      (v.trans u).2
    have j := e.allowed U size sub _ (k.property.trans (Cantor.right_le_pair m k.val)) hit
    rw [Cantor.unpair_pair] at j
    exact ⟨t,v.trans (u.trans cb),j⟩
  · intro g cut
    apply (some_at ..).mpr
    intro b l
    have m' : m ∈ known L b.first U := (L U m).down l.1 g
    obtain ⟨q,e,k,d,t⟩ := Q.mark (retype (known L b.first) b.part) size m' cut
    let a' : Combined L := ⟨b.first,retype _ q⟩
    exact ⟨a',⟨le_rfl,e⟩,⟨k,d⟩,holds (t x (by simp [U])),
      holds (t y (by simp [U])),holds (t z (by simp [U]))⟩

end Combined

end Continuum.Iteration.Prescribe
end
