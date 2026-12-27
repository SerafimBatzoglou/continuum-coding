import OmegaAD.Modulus

/-! A limit point cannot lose all markers in a row. First prove
that any present marker determines the corresponding input bit.
Use countable decisions at the induction step. -/
noncomputable section
namespace OmegaAD.Space
open Continuum Value Set Cardinal Forcing
variable {P : Type} [Preorder P] {e : Table} {p q : P} {C : Bits} {A : Name P}

def copy (e : Table) (C : Bits) (z : Name P) := push e (wire C z)
def back (A : Name P) := track 1 (Read coords A)

theorem back_copy (s : CS.Sound P) (all : ∀ w, e.Covers w) (C : Bits) (z : Name P) :
    back (copy e C z) = z := by
  rw [back,copy,read s all,wire,extract]
  simp

def LimitPoint (e : Table) (C : Bits) (A : Name P) (p : P) :=
  ∀ q ≤ p, ∀ b, ∃ r ≤ q, ∃ z, Near b A (copy e C z) r

def Has (A : Name P) (p : P) (a : I) :=
  ∀ q ≤ p, ∃ r ≤ q, ∃ v : I × Bool, (A (coords.mark (a,v))).atCond r

theorem LimitPoint.bit (h : LimitPoint e C A p) {a i : I} {t : Bool}
    (l : q ≤ p) (u : (A (coords.mark (a,i,t))).atCond q) :
    (Read coords A a).atCond q ↔ t = true := by
  constructor
  · intro m
    obtain ⟨r,k,j,v⟩ := (some_at ..).mp m q le_rfl
    let x := coords.mark (a,i,t)
    let y := coords.mark (a,j,true)
    obtain ⟨w,d,z,n⟩ := h r (k.trans l) (inc (max x y))
    have m₁ := (n x ((le_max_left ..).trans_lt (inc_higher _)) w le_rfl).mp
      (Value.down _ (d.trans k) u)
    have m₂ := (n y ((le_max_right ..).trans_lt (inc_higher _)) w le_rfl).mp
      (Value.down _ d v)
    have e₁ := ((at_mark e (wire C z) a i t).mp m₁).2.2 w le_rfl
    have e₂ := ((at_mark e (wire C z) a j true).mp m₂).2.2 w le_rfl
    exact e₁.mp (e₂.mpr rfl)
  · rintro rfl
    exact (le_iSup (fun j => A (coords.mark (a,j,true))) i) q u

variable (s : CS.Sound P) (h : LimitPoint e C A p)
include s h

theorem capture (a : I) (prev : ∀ j < a, Has A p j) (l : q ≤ p) :
    ∃ r ≤ q, ∃ b, ∀ v ≤ r, ∀ z, Near b A (copy e C z) v →
      Near a (Read coords A) (wire C z) v := by
  let F (j : Iio a) (u : I × Bool) := A (coords.mark (j.val,u))
  obtain ⟨r,k,g,m⟩ := s.old _ (Index.small a) _ F q (fun j =>
    (some_at ..).mpr fun v t => prev j.val j.property v (t.trans l))
  obtain ⟨b,hb⟩ := smallBound (Index.small a) (fun j => coords.mark (j.val,g j))
  refine ⟨r,k,b,?_⟩
  intro v d z n j c w t
  let y : Iio a := ⟨j,c⟩
  have u := Value.down _ (t.trans d) (m y)
  have f := (n _ (hb y) w t).mp u
  exact (h.bit (t.trans (d.trans (k.trans l))) (i := (g y).1) (t := (g y).2) u).trans
    (((at_mark e (wire C z) j (g y).1 (g y).2).mp f).2.2 w le_rfl).symm

theorem all_rows (all : ∀ w, e.Covers w) (a : I) : Has A p a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro q l
    obtain ⟨r,k,b,t⟩ := capture s h a ih l
    obtain ⟨u,d,i,_,g⟩ := total s all (Read coords A) r a
    obtain ⟨len,word,_⟩ := (at_mark ..).mp g
    let x (t : Bool) := coords.mark (a,i,t)
    let B := max b (inc (max (x true) (x false)))
    obtain ⟨v,j,z,n⟩ := h u (d.trans (k.trans l)) B
    have m := t v (j.trans d) z (fun y c => n y (c.trans_le (le_max_left ..)))
    obtain ⟨w,f,S,φ⟩ := s.nn Unit (Cardinal.mk_le_aleph0.trans_lt aleph0_lt_aleph_one)
      (fun _ => wire C z a) v
    obtain ⟨o,ho⟩ := Layout.bit_exists (() ∈ S)
    have bnd : x o < B := by
      have y : x o ≤ max (x true) (x false) := by cases o <;> simp
      exact (y.trans_lt (inc_higher _)).trans_le (le_max_right ..)
    refine ⟨w,f.trans (j.trans (d.trans k)),(i,o),(n _ bnd w f).mpr ?_⟩
    exact (at_mark ..).mpr ⟨len,fun y c r e => (m y c r (e.trans f)).symm.trans
      (word y c r (e.trans (f.trans j))),fun r e => (φ () r e).trans ho.symm⟩

end OmegaAD.Space
