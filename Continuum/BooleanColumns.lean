module

public import Continuum.BooleanLaws
public import Continuum.Reading

/-! # Exact Boolean column values for the finite forcing, with no filter assumption -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest
open SmallName Value Set Test

variable {P : Type} [Preorder P] {V : Type}

abbrev Real (P : Type) [Preorder P] := ℕ → ℕ → Value P

def columns (x y z : Real P) (m : ℕ) : Value P :=
  ⨅ cut : ℕ, ⨆ k : {k : ℕ // cut ≤ k}, x m k.val ⊓ (y m k.val ⊓ z m k.val)

variable (L : Set V → RealCode)

def generic (a : V) : Real (Q L) := fun m k =>
  close fun p => p.bit a (Cantor.pair m k)

theorem at_bit {p : Q L} {x : V} {m k : ℕ} (h : p.bit x (Cantor.pair m k)) :
    (generic L x m k).atCond p :=
  fun q l => ⟨q,le_rfl,Q.keeps l h⟩

theorem simultaneous {p : Q L} {x y z : V} {m k : ℕ}
    (h : (generic L x m k ⊓ (generic L y m k ⊓ generic L z m k)).atCond p) :
    ∃ q ≤ p, q.Hit {x,y,z} (Cantor.pair m k) := by
  obtain ⟨r,rp,a⟩ := h.1 p le_rfl
  obtain ⟨s,sr,b⟩ := h.2.1 r rp
  obtain ⟨t,ts,c⟩ := h.2.2 s (sr.trans rp)
  refine ⟨t,ts.trans (sr.trans rp),?_⟩
  intro v hv
  simp only [mem_insert_iff,mem_singleton_iff] at hv
  rcases hv with rfl|rfl|rfl
  · exact Q.keeps (ts.trans sr) a
  · exact Q.keeps ts b
  · exact c

theorem exact_columns (x y z : V) (hd : Distinct x y z) (m : ℕ) :
    columns (generic L x) (generic L y) (generic L z) m =
    Value.const (Q L) (m ∈ L {x,y,z}) := by
  let s : Set V := {x,y,z}
  have size : s.ncard = 3 := ncard_eq_three.mpr ⟨x,y,z,hd.1,hd.2.1,hd.2.2,rfl⟩
  apply Value.ext
  intro p
  rw [columns,all_at]
  constructor
  · intro h
    change m ∈ L s
    by_contra no
    obtain ⟨q,qp,_,neg⟩ := Q.dense_requirement p size m 0
    obtain ⟨r,rq,k,g⟩ := (some_at ..).mp (h q.len) q qp
    obtain ⟨t,tr,hit⟩ := simultaneous L g
    exact neg no t (tr.trans rq) k.val k.property hit
  · intro h cut
    apply (some_at ..).mpr
    intro q _
    obtain ⟨r,rq,pos,_⟩ := Q.dense_requirement q size m cut
    obtain ⟨k,late,hit⟩ := pos h
    exact ⟨r,rq,⟨k,late⟩,at_bit L (hit x (by simp [s])),
      at_bit L (hit y (by simp [s])),at_bit L (hit z (by simp [s]))⟩

end Continuum.BooleanTest
end
