import SingularLocalCard
noncomputable section
namespace Singular.Rows
open Continuum Language Godel Syntax Cardinal Ordinal Ranks SingularProduct
open FiniteHeight (base)
def cardAt (n : ℕ) : Z := (base n).ord.toZFSet
def Odd (M t : Z) :=
  ∃ S ∈ M, t ∈ S ∧ ∀ x ∈ S, ∃ y ∈ x, Advance M y x ∧
    (Checks.Omega belongs y ∨ ∃ z ∈ S, Advance M z y)
def Place (M t p : Z) := Odd M t ∧ p ∈ t ∧ ∀ x ∈ t, Odd M x → ¬p ∈ x

variable {W : Type 1} {α : Type} {v : Env W α} {a b c : W → Z}
theorem synOdd (i : Term v a) (j : Term v b) :
    Built v (fun w => Odd (a w) (b w)) := by
  unfold Odd
  repeat' first | apply synAdvance | apply synOmega | matrixStep

theorem synPlace (i : Term v a) (j : Term v b) (k : Term v c) :
    Built v (fun w => Place (a w) (b w) (c w)) := by
  unfold Place
  repeat' first | apply synOdd | matrixStep

theorem heights {n m : ℕ} : cardAt n ∈ cardAt m ↔ n < m := by
  rw [cardAt,cardAt,toZFSet_mem_toZFSet_iff,ord_lt_ord]
  exact (show StrictMono base from fun _ _ h => FiniteHeight.strict h).lt_iff_lt

theorem htEq (n : ℕ) : (cardAt n).card = base n := (card_toZFSet _).trans (card_ord _)
theorem omegaEq (x : Z) : Checks.Omega belongs x ↔ x = cardAt 0 := by
  rw [FiniteHeight.omega_inV,cardAt,FiniteHeight.base0,ord_aleph0]
  rfl

variable {M t : Z} (l : Local K M)
include l
theorem localCard (n : ℕ) : cardAt n ∈ M :=
  (l.ord (ZFSet.isOrdinal_toZFSet _)).mpr
    (toZFSet_mem_toZFSet_iff.mpr (ord_lt_ord.mpr (aleph_lt_aleph.mpr (natCast_lt_omega0 n))))

theorem advance {x : Z} (i : ℕ) (h : x ∈ M) :
    Advance M (cardAt i) x ↔ x = cardAt (i+1) := by
  rw [l.step (localCard l _) h,htEq,FiniteHeight.succ]
  exact ⟨fun d => d.1,fun e => ⟨e,by rw [e]; exact heights.mpr (Nat.lt_succ_self _)⟩⟩

theorem odd_iff : Odd M t ↔ ∃ n : ℕ, t = cardAt (2*n+1) := by
  constructor
  · rintro ⟨S,k,m,s⟩
    induction t using ZFSet.inductionOn with
    | _ x ih =>
      obtain ⟨y,b,r,a|⟨z,f,g⟩⟩ := s _ m
      · obtain rfl := (omegaEq _).mp a
        exact ⟨0,(advance l 0 (l.down k m)).mp r⟩
      · obtain ⟨n,rfl⟩ := ih z (r.1.mem_trans g.2.1 b) f
        obtain rfl := (advance l _ (l.down (l.down k m) b)).mp g
        exact ⟨n+1,by rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega]
                      exact (advance l _ (l.down k m)).mp r⟩
  · rintro ⟨n,rfl⟩
    let S := (cardAt (2*n+2)).sep fun x => ∃ j : ℕ, x = cardAt (2*j+1)
    have small : S ∈ M := l.sub (fun _ e => (ZFSet.mem_sep.mp e).1) (localCard l _)
    have step (i : ℕ) := (advance l i (localCard l (i+1))).mpr rfl
    refine ⟨S,small,ZFSet.mem_sep.mpr ⟨heights.mpr (by omega),n,rfl⟩,?_⟩
    intro x m
    obtain ⟨b,j,rfl⟩ := ZFSet.mem_sep.mp m
    refine ⟨_,(step (2*j)).2.1,step (2*j),?_⟩
    cases j with
    | zero => exact Or.inl ((omegaEq _).mpr rfl)
    | succ j =>
      right
      have p := heights.mp b
      exact ⟨cardAt (2*j+1),ZFSet.mem_sep.mpr ⟨heights.mpr (by omega),j,rfl⟩,
        (advance l _ (localCard l _)).mpr (by rw [show 2*(j+1) = 2*j+1+1 by omega])⟩

theorem place_iff (p : Bits) : Place M t (pt p) ↔ t = cardAt (2*rowOf p+1) := by
  classical
  have early (n) : pt p ∈ cardAt (2*n+1) ↔ Continuum.Index.rank p < (width n).ord :=
    toZFSet_mem_toZFSet_iff
  have atRow := (early (rowOf p)).mpr (Nat.find_spec (reaches p))
  constructor
  · rintro ⟨o,e,h⟩
    obtain ⟨n,rfl⟩ := (odd_iff l).mp o
    have lo : rowOf p ≤ n := Nat.find_min' (reaches p) ((early n).mp e)
    have eq : n = rowOf p := by
      by_contra! bad
      exact h _ (heights.mpr (show 2*rowOf p+1 < 2*n+1 by omega))
        ((odd_iff l).mpr ⟨_,rfl⟩) atRow
    rw [eq]
  · rintro rfl
    refine ⟨(odd_iff l).mpr ⟨_,rfl⟩,atRow,?_⟩
    intro x m o e
    obtain ⟨n,rfl⟩ := (odd_iff l).mp o
    have b := heights.mp m
    have lo : rowOf p ≤ n := Nat.find_min' (reaches p) ((early n).mp e)
    omega

end Singular.Rows
end
