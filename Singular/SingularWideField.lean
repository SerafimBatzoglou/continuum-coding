import SingularWideAddress
noncomputable section
namespace Singular.Wide
open Continuum Language Godel Syntax Cardinal Ordinal Ranks
open SingularProduct.Moving (Page mark mark_lt mark_inj history place Prefix Agree)
variable {κ : Cardinal.{0}} {M t x r : Z}

def Coordinates (M t x w : Z) :=
  w.IsOrdinal ∧ ∃ o ∈ M, o = Num 0 ∧ RanksTo M w ⟨t,x,o,o⟩
def Skip (M z t x : Z) :=
  ∃ w ∈ M, Coordinates M t x w ∧ ∃ o ∈ M, o = Num 0 ∧
    ∃ d ∈ M, d = Num 1 ∧ RanksTo M z ⟨d,w,o,o⟩
def Cell (M z t x k y : Z) :=
  ∃ w ∈ M, Coordinates M t x w ∧ ∃ d ∈ M, d = Num 2 ∧ RanksTo M z ⟨d,w,k,y⟩

variable {W : Type 1} {α : Type} {v : Env W α} {a b c d e f : W → Z}
theorem synCoordinates (i : Term v a) (j : Term v b) (k : Term v c) (h : Term v d) :
    Built v (fun w => Coordinates (a w) (b w) (c w) (d w)) := by
  unfold Coordinates
  repeat' first | apply relOrd | apply synRanksTo | apply synNum | quadStep
theorem synSkip (i : Term v a) (j : Term v b) (k : Term v c) (h : Term v d) :
    Built v (fun w => Skip (a w) (b w) (c w) (d w)) := by
  unfold Skip
  repeat' first | apply synCoordinates | apply synRanksTo | apply synNum | quadStep
theorem synCell (i : Term v a) (j : Term v b) (k : Term v c) (h : Term v d)
    (u : Term v e) (s : Term v f) :
    Built v (fun w => Cell (a w) (b w) (c w) (d w) (e w) (f w)) := by
  unfold Cell
  repeat' first | apply synCoordinates | apply synRanksTo | apply synNum | quadStep

theorem numMem (l : Local κ M) (n : ℕ) : Num n ∈ M := by
  rw [Num,← pt_nat l.big.le]
  exact l.point _

namespace Zone
variable (u : Zone κ) (l : Local κ M) {z w : Z}
include l

theorem ranks (h : z ∈ κ.ord.toZFSet) (a : Four κ) :
    RanksTo M z (put a) ↔ z = pt ((quad u.big.le).rank a) := by
  obtain ⟨x,rfl⟩ := pt_onto h
  rw [ranksTo l,pt_inj.eq_iff]
  exact eq_comm

theorem coords (i : Page κ) (m : w ∈ M) :
    Coordinates M (mark i.a) (pt i.x) w ↔ w = pt (u.rowKey i) := by
  let a : Four κ := (u.top i,promote (i.little u.singular).le i.x,u.tag 0,u.tag 0)
  have eq : put a = ⟨mark i.a,pt i.x,Num 0,Num 0⟩ := by
    simp only [put,a,topPt,promoted,tag,pt_nat,Num]
  constructor
  · rintro ⟨o,_,_,rfl,h⟩
    rw [← eq] at h
    exact (u.ranks l ((l.ord o).mp m) a).mp h
  · rintro rfl
    refine ⟨ZFSet.isOrdinal_toZFSet _,_,numMem l 0,rfl,?_⟩
    rw [← eq]
    exact (u.ranks l (pt_in _) a).mpr rfl

theorem flag (h : z ∈ κ.ord.toZFSet) (i : I κ) :
    Rows.Flag M z (pt i) ↔ z = u.address (.flag i) := by
  have eq : put (u.raw (.flag i)) = ⟨Num 0,pt i,Num 0,Num 0⟩ := by
    simp only [put,raw,tag,pt_nat,Num]
  constructor
  · rintro ⟨_,_,_,rfl,t⟩
    rw [← eq] at t
    exact (u.ranks l h _).mp t
  · intro t
    refine ⟨ZFSet.isOrdinal_toZFSet _,_,numMem l 0,rfl,?_⟩
    rw [← eq]
    exact (u.ranks l h _).mpr t

theorem skip (h : z ∈ κ.ord.toZFSet) (i : Page κ) :
    Skip M z (mark i.a) (pt i.x) ↔ z = u.address (.skip i) := by
  have eq : put (u.raw (.skip i)) = ⟨Num 1,pt (u.rowKey i),Num 0,Num 0⟩ := by
    simp only [put,raw,tag,pt_nat,Num]
  constructor
  · rintro ⟨w,m,t,_,_,rfl,_,_,rfl,k⟩
    obtain rfl := (u.coords l i m).mp t
    rw [← eq] at k
    exact (u.ranks l h _).mp k
  · intro t
    refine ⟨_,l.point _,(u.coords l i (l.point _)).mpr rfl,
      _,numMem l 0,rfl,_,numMem l 1,rfl,?_⟩
    rw [← eq]
    exact (u.ranks l h _).mpr t

theorem cell (h : z ∈ κ.ord.toZFSet) (i : Page κ) (k y : i.N) :
    Cell M z (mark i.a) (pt i.x) (pt k) (pt y) ↔ z = u.address (.cell i k y) := by
  have eq : put (u.raw (.cell i k y)) = ⟨Num 2,pt (u.rowKey i),pt k,pt y⟩ := by
    simp only [put,raw,tag,pt_nat,Num,nodePt]
  constructor
  · rintro ⟨w,m,t,_,_,rfl,b⟩
    obtain rfl := (u.coords l i m).mp t
    rw [← eq] at b
    exact (u.ranks l h _).mp b
  · intro t
    refine ⟨_,l.point _,(u.coords l i (l.point _)).mpr rfl,_,numMem l 2,rfl,?_⟩
    rw [← eq]
    exact (u.ranks l h _).mpr t

end Zone

end Singular.Wide
end
