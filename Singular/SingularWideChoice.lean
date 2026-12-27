import SingularWideTwins
noncomputable section
namespace Singular.Wide
open Continuum Language Godel Syntax Cardinal Ordinal Ranks LevelTree
open SingularProduct (Twin)
open SingularProduct.Moving (Tag)
open Singular.Rows (Basic synBasic Extends IsNode Common Every SomeNode Shape Complete
  synShape synComplete synTr Deck Along Meet Extra ExtraMeet synDeck synMeet
  synAlong synExtra synExtraMeet side sides valuesOf atIdx)
variable {κ : Cardinal.{0}}
variable {n : Row κ} {M L P : Z} {T : Family n}

abbrev Correct {n : Row κ} (T : Family n) := SingularProduct.Moving.Correct (a := n.a) T
theorem test_iff (l : Local κ M) :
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

abbrev Triple (n : Row κ) := Labels n × N n × N n
def rowAtom (p : Triple n) := tr (label p.1) (pt p.2.1) (pt p.2.2)
theorem rowAtomInj : Function.Injective (rowAtom (n := n)) := by
  intro p q h
  obtain ⟨a,c⟩ := ZFSet.pair_inj.mp h
  obtain ⟨b,d⟩ := ZFSet.pair_inj.mp a
  exact Prod.ext (labelsInj b) (Prod.ext (pt_inj d) (pt_inj c))

theorem tripleSize (n : Row κ) : #(Triple n) ≤ ht n := by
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


section
def Candidate (M t r i : Z) :=
  ∃ L ∈ M, ∃ P ∈ M, ∃ c ∈ M, c = pr L P ∧ Test M t r L P ∧ Ranks.Gives M i c
def Selected (M t r L P : Z) :=
  Test M t r L P ∧ ∃ c ∈ M, c = pr L P ∧
    ∃ i ∈ M, i.IsOrdinal ∧ Ranks.Gives M i c ∧ ∀ j ∈ i, ¬Candidate M t r j

variable {W : Type 1} {α : Type} {v : Env W α} {a b c d e : W → Z}
theorem synCandidate (i : Term v a) (j : Term v b) (k : Term v c) (s : Term v d) :
    Built v (fun w => Candidate (a w) (b w) (c w) (d w)) := by
  unfold Candidate
  repeat' first | apply synTest | apply synGives | matrixStep
theorem synSelected (i : Term v a) (j : Term v b) (k : Term v c) (s : Term v d)
    (t : Term v e) :
    Built v (fun w => Selected (a w) (b w) (c w) (d w) (e w)) := by
  unfold Selected
  repeat' first | apply synTest | apply synGives | apply synCandidate | matrixStep

variable {n : Row κ} {M t r L P L₂ P₂ : Z}

theorem selectedUnique (l : Local κ M) (a : L ∈ M) (b : P ∈ M) (c : L₂ ∈ M) (d : P₂ ∈ M)
    (h : Selected M t r L P) (g : Selected M t r L₂ P₂) :
    L = L₂ ∧ P = P₂ := by
  obtain ⟨m,_,p,rfl,i,u,o,v,lo⟩ := h
  obtain ⟨k,_,q,rfl,j,s,w,y,low⟩ := g
  obtain ⟨x,rfl⟩ := pt_onto ((l.ord o).mp u)
  obtain ⟨z,rfl⟩ := pt_onto ((l.ord w).mp s)
  rcases lt_trichotomy x z with h|h|h
  · exact (low _ (pt_lt.mpr h) ⟨L,a,P,b,_,p,rfl,m,v⟩).elim
  · subst z
    exact ZFSet.pair_inj.mp (((gives l _ _).mp v).trans ((gives l _ _).mp y).symm)
  · exact (lo _ (pt_lt.mpr h) ⟨L₂,c,P₂,d,_,q,rfl,k,y⟩).elim

theorem selectedExists (l : Local κ (site κ)) (T : Family n) (h : Correct T) :
    ∃ L ∈ site κ, ∃ P ∈ site κ, Selected (site κ) (widthSet n) (heightSet n) L P := by
  let eligible := {i : I κ | Candidate (site κ) (widthSet n) (heightSet n) (pt i)}
  have e : eligible.Nonempty := by
    obtain ⟨A,B,u,v,k⟩ := presentation T
    have c := incl l (prSmall u v)
    obtain ⟨j,d⟩ := (Ranks.list_iff l.big.le _).mpr c
    exact ⟨j,A,incl l u,B,incl l v,_,c,rfl,(test_iff l).mpr ⟨T,k,h⟩,
      (gives l j _).mpr d.symm⟩
  obtain ⟨i,t,minimal⟩ := wellFounded_lt.has_min eligible e
  obtain ⟨A,a,B,b,_,c,rfl,g,d⟩ := t
  refine ⟨A,a,B,b,g,_,c,rfl,pt i,l.point _,ZFSet.isOrdinal_toZFSet _,d,?_⟩
  intro j m y
  obtain ⟨x,rfl⟩ := pt_onto ((ZFSet.isOrdinal_toZFSet _).mem_trans m (pt_in i))
  exact minimal x y (pt_lt.mp m)

def Canonical (T : Family n) :=
  ∃ L ∈ site κ, ∃ P ∈ site κ, Selected (site κ) (widthSet n) (heightSet n) L P ∧ Builds L P T


end

open SingularProduct.Moving (Table Sound Arithmetic Published makeFamily succ_lt)
def row (s : κ.IsSingular) (a : Cardinal.{0}) (i : ℵ₀ ≤ a) (k : a < κ) : Row κ :=
  ⟨a,i,succ_lt s (succ_lt s k)⟩
def Chosen (s : κ.IsSingular) (T : SingularProduct.Moving.Table κ) :=
  ∀ a i k, Canonical (n := row s a i k) (T a i k)

theorem localL (L : Singular.LocalGround κ) (s : κ.IsSingular) (c : κ.ord.cof = ℵ₀) :
    Local κ (site κ) := by
  have h := c.symm.trans_lt s.cof_ord_lt
  exact ⟨h,fun x => (site_eq h).trans ⟨And.right,fun m => ⟨L.below le_rfl x m,m⟩⟩⟩

theorem canonical (s : κ.IsSingular) (l : Local κ (site κ)) (h : Arithmetic κ)
    (src : Published κ) : ∃ T : SingularProduct.Moving.Table κ, Sound T ∧ Chosen s T := by
  have atRow (a : Cardinal.{0}) (i : ℵ₀ ≤ a) (k : a < κ) :
      ∃ T : Family (row s a i k), Correct T ∧ Canonical T := by
    obtain ⟨S,d⟩ := makeFamily h src i k
    obtain ⟨A,u,B,v,e⟩ := selectedExists (n := row s a i k) l S d
    obtain ⟨F,z,w⟩ := (test_iff l).mp e.1
    exact ⟨F,w,A,u,B,v,e,z⟩
  choose T u v using atRow
  exact ⟨T,u,v⟩

end Singular.Wide
end
