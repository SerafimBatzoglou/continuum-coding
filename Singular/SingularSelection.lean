import SingularRows
noncomputable section
namespace Singular.Rows
open Continuum Language Godel Syntax Cardinal Ordinal Ranks SingularProduct Read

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

variable {n : ℕ} {M t r L P L₂ P₂ : Z}

theorem selectedUnique (l : Local K M) (a : L ∈ M) (b : P ∈ M) (c : L₂ ∈ M) (d : P₂ ∈ M)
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

theorem selectedExists (l : Local K (site K)) (T : Family n) (h : Correct T) :
    ∃ L ∈ site K, ∃ P ∈ site K, Selected (site K) (widthSet n) (heightSet n) L P := by
  let eligible := {i : I K | Candidate (site K) (widthSet n) (heightSet n) (pt i)}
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
  ∃ L ∈ site K, ∃ P ∈ site K, Selected (site K) (widthSet n) (heightSet n) L P ∧ Builds L P T

theorem chosenForest (l : Local K (site K)) (h : Arithmetic) (s : FreeInput) :
    ∃ T : Trees, Forest T ∧ (∀ n i, (T n i).Normal) ∧ ∀ n, Canonical (T n) := by
  have row (k : ℕ) : ∃ T : Family k, Correct T ∧ Canonical T := by
    obtain ⟨S,d⟩ := existsRow h s k
    obtain ⟨A,a,B,b,e⟩ := selectedExists l S d
    obtain ⟨F,z,v⟩ := (test_iff l).mp e.1
    exact ⟨F,v,A,a,B,b,e,z⟩
  choose T u v using row
  exact ⟨T,⟨labels,fun k => (u k).split,fun k => (u k).closed,
    fun k => (u k).independent,fun k => (u k).twin⟩,fun k => (u k).normal,v⟩

end Singular.Rows
end
