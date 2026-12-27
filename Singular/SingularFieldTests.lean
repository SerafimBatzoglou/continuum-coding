import SingularOdd
noncomputable section
namespace Singular.Rows
open Continuum Language Godel Syntax Cardinal Ordinal Ranks SingularProduct Read

def Flag (M z p : Z) := p.IsOrdinal ∧
  ∃ e ∈ M, e = Num 0 ∧ RanksTo M z ⟨e,p,e,e⟩
def Cell (M z p k y : Z) :=
  ∃ t ∈ M, ∃ r ∈ M, Place M t p ∧ Advance M t r ∧ k ∈ r ∧ y ∈ r ∧
    ∃ e ∈ M, e = Num 1 ∧ RanksTo M z ⟨e,p,k,y⟩

variable {W : Type 1} {α : Type} {v : Env W α} {a b c d e : W → Z}
theorem synFlag (i : Term v a) (j : Term v b) (k : Term v c) :
    Built v (fun w => Flag (a w) (b w) (c w)) := by
  unfold Flag
  apply both (relOrd k)
  apply Syntax.one i
  apply both (synNum _ (last _))
  apply synRanksTo <;> repeat' quadStep

theorem synCell (i : Term v a) (j : Term v b) (k : Term v c) (s : Term v d) (u : Term v e) :
    Built v (fun w => Cell (a w) (b w) (c w) (d w) (e w)) := by
  unfold Cell
  repeat' first | apply synPlace | apply synAdvance | apply synRanksTo | apply synNum | quadStep

theorem liftPoint {n : ℕ} (i : N n) : pt (liftHt n i) = pt i := by
  rw [pt,liftHt,Packing.lift_eq,pt]

theorem memHeight {n : ℕ} (i : N n) : pt i ∈ cardAt (2*n+2) := pt_in i

theorem rowpoint {n : ℕ} (i : Places n) :
    cardAt (2*rowOf i.val+1) = cardAt (2*n+1) := by rw [i.property]

variable {M x y p k : Z} (l : Local K M)
include l
theorem localNum (n : ℕ) : Num n ∈ M := by
  rw [Num,← pt_nat l.big.le]
  exact l.point _

theorem flag_iff (hx : x ∈ top.val) (hp : p ∈ M) :
    Flag M x p ↔ ∃ i : Bits, p = pt i ∧ x = flag i := by
  obtain ⟨u,rfl⟩ := pt_onto hx
  constructor
  · rintro ⟨o,_,_,rfl,g⟩
    obtain ⟨i,rfl⟩ := pt_onto ((l.ord o).mp hp)
    have eq : Ranks.put (SingularProduct.raw (.inl i)) = ⟨Num 0,pt i,Num 0,Num 0⟩ := by
      simp only [Ranks.put,SingularProduct.raw,tag,pt_nat,Num]
    rw [← eq] at g
    exact ⟨i,rfl,congrArg pt ((ranksTo l _ _).mp g).symm⟩
  · rintro ⟨i,rfl,h⟩
    refine ⟨ZFSet.isOrdinal_toZFSet _,_,localNum l 0,rfl,?_⟩
    have eq : Ranks.put (SingularProduct.raw (.inl i)) = ⟨Num 0,pt i,Num 0,Num 0⟩ := by
      simp only [Ranks.put,SingularProduct.raw,tag,pt_nat,Num]
    rw [← eq,ranksTo l]
    exact pt_inj h.symm

omit l in
theorem cellQuad {n : ℕ} (i : Places n) (k y : N n) :
    Ranks.put (SingularProduct.raw (.inr ⟨n,i,k,y⟩)) = ⟨Num 1,pt i.val,pt k,pt y⟩ := by
  simp only [Ranks.put,SingularProduct.raw,tag,pt_nat,Num,liftPoint]

theorem cell_iff (hx : x ∈ top.val) : Cell M x p k y ↔
    ∃ n, ∃ i : Places n, ∃ u v : N n, p = pt i.val ∧ k = pt u ∧ y = pt v ∧ x = cell i u v := by
  obtain ⟨a,rfl⟩ := pt_onto hx
  constructor
  · rintro ⟨t,_,r,hr,h,m,hk,hy,_,_,rfl,f⟩
    obtain ⟨n,rfl⟩ := (odd_iff l).mp h.1
    have hp : p ∈ K.ord.toZFSet := (ZFSet.isOrdinal_toZFSet _).mem_trans h.2.1
      ((l.ord (ZFSet.isOrdinal_toZFSet _)).mp (localCard l _))
    obtain ⟨i,rfl⟩ := pt_onto hp
    have eq := (place_iff l i).mp h
    have ne : rowOf i = n := by
      have less : ∀ j k : ℕ, cardAt j = cardAt k → j ≤ k := by
        intro j k e
        by_contra! gt
        have v := ZFSet.rank_lt_of_mem (heights.mpr gt)
        rw [e] at v
        exact lt_irrefl _ v
      have h1 := less _ _ eq
      have h2 := less _ _ eq.symm
      omega
    obtain rfl := (advance l _ hr).mp m
    obtain ⟨u,rfl⟩ := pt_onto (μ := ht n) hk
    obtain ⟨v,rfl⟩ := pt_onto (μ := ht n) hy
    let j : Places n := ⟨i,ne⟩
    rw [← cellQuad j u v,ranksTo l] at f
    exact ⟨n,j,u,v,rfl,rfl,rfl,congrArg pt f.symm⟩
  · rintro ⟨n,i,u,v,rfl,rfl,rfl,g⟩
    refine ⟨_,localCard l (2*n+1),_,localCard l (2*n+2),(place_iff l _).mpr
      (rowpoint i).symm,(advance l _ (localCard l _)).mpr rfl,memHeight _,memHeight _,
      _,localNum l 1,rfl,?_⟩
    rw [← cellQuad i u v,ranksTo l]
    exact pt_inj g.symm

end Singular.Rows
end
