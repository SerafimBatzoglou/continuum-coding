import SingularSliceSyntax
noncomputable section
namespace Singular.Rows
open Continuum Language Godel Syntax Cardinal Ordinal Ranks SingularProduct Read
open LevelTree
variable {n : ℕ} {M L P : Z} {T : Family n}

structure Correct (T : Family n) : Prop where
  normal : ∀ i, (T i).Normal
  split : ∀ i, (T i).Splitting
  closed : ∀ i, NodeClosed (width n) (T i)
  independent : Independent (width n) T
  twin : ∀ i, Twin (width n) T i

theorem test_iff (l : Local K M) :
    Test M (widthSet n) (heightSet n) L P ↔
      ∃ T : Family n, Builds L P T ∧ Correct T := by
  constructor
  · rintro ⟨g,u,v⟩
    have find (i : Labels n) := g (label i) (incl l (labelSmall i))
      ((label_iff l _).mpr ⟨i,rfl⟩)
    choose F b using fun i => basic_iff.mp (find i).1
    have shape (i) := (b i).shape.mp (find i).2.1
    exact ⟨F,b,fun i => (shape i).1,fun i => (shape i).2,
      fun i => ((b i).complete l).mp (find i).2.2,(independent_iff l b).mp u,
      (twice_iff l b).mp v⟩
  · rintro ⟨F,b,g⟩
    refine ⟨?_,(independent_iff l b).mpr g.independent,(twice_iff l b).mpr g.twin⟩
    intro i _ h
    obtain ⟨j,rfl⟩ := (label_iff l _).mp h
    exact ⟨basic_iff.mpr ⟨F j,b j⟩,(b j).shape.mpr ⟨g.normal j,g.split j⟩,
      ((b j).complete l).mpr (g.closed j)⟩

abbrev Triple (n : ℕ) := Labels n × N n × N n
def rowAtom (p : Triple n) := tr (label p.1) (pt p.2.1) (pt p.2.2)
theorem rowAtomInj : Function.Injective (rowAtom (n := n)) := by
  intro p q h
  obtain ⟨a,c⟩ := ZFSet.pair_inj.mp h
  obtain ⟨b,d⟩ := ZFSet.pair_inj.mp a
  exact Prod.ext (labelsInj b) (Prod.ext (pt_inj d) (pt_inj c))

theorem tripleSize (n : ℕ) : #(Triple n) ≤ ht n := by
  have inf := (htReg n).unct.le
  simp only [Triple,mk_prod,Cardinal.lift_id,show #(N n) = ht n from mk_ord_toType _,
    mul_eq_self inf]
  exact (mul_le_mul' ((labels n).trans (widthBound _)) le_rfl).trans_eq (mul_eq_self inf)

def describe (R : Labels n → N n → N n → Prop) :=
  ZFSet.range fun v : {p : Triple n // R p.1 p.2.1 p.2.2} => rowAtom v.val

theorem described (R : Labels n → N n → N n → Prop) (i : Labels n) (x y : N n) :
    tr (label i) (pt x) (pt y) ∈ describe R ↔ R i x y := by
  rw [describe,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨p,h⟩,e⟩
    obtain rfl : p = (i,x,y) := rowAtomInj e
    exact h
  · exact fun h => ⟨⟨(i,x,y),h⟩,rfl⟩

theorem describedSmall (R : Labels n → N n → N n → Prop) : H n (describe R) :=
  gather _ ((mk_le_of_injective Subtype.val_injective).trans (tripleSize _))
    fun _ => trSmall (labelSmall _) (ptSmall _) (ptSmall _)

theorem presentation (T : Family n) : ∃ L P, H n L ∧ H n P ∧ Builds L P T := by
  let A (i : Labels n) (k y : N n) := y ∈ (T i).level k
  let B (i : Labels n) := (T i).pred
  exact ⟨describe A,describe B,describedSmall A,describedSmall B,
    fun i => ⟨described A i,described B i⟩⟩

theorem existsRow (h : Arithmetic) (s : FreeInput) (n : ℕ) : ∃ T : Family n, Correct T := by
  obtain ⟨F,g,norm⟩ := makeForest h s Labels labels
  exact ⟨F n,norm n,g.split n,g.closed n,g.independent n,g.twin n⟩

end Singular.Rows
end
