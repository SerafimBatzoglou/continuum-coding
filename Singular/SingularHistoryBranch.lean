import SingularHistory
/-! A branch above the ground forcing size identifies its entire history.
The subforest is allowed to omit further labels. -/
noncomputable section
namespace SingularProduct.Moving
open Continuum Cardinal Set LevelTree Singular.Godel
variable {κ a : Cardinal.{0}} {S : Scale κ} {T : Table κ}
    {Q X : Type} [Preorder Q]

theorem singleCC {F : Family a} (c : Correct F) (inf : ℵ₀ ≤ a) (x : Tag a) :
    ChainCondition (Order.succ (Order.succ a)) (F x).Node := by
  have sz : #({x} : Set (Tag a)) < Order.succ a := by
    rw [mk_singleton]
    exact one_lt_aleph0.trans_le (inf.trans (Order.le_succ _))
  intro f
  obtain ⟨i,j,d,p,l,r⟩ := c.independent _ sz (fun i => Product.single (f i))
  let k : ↥({x} : Set (Tag a)) := ⟨x,rfl⟩
  exact ⟨i,j,d,p k,l k,r k⟩

def selected (S : Scale κ) (n : ℕ) : Set (Tag (S.prev n)) :=
  {u | S.Active (S.prev n) (history (S.inf n) u.1)}

abbrev Total (S : Scale κ) (T : Table κ) (Q X : Type) [Preorder Q] :=
  Outer S (rows S T) (selected S) Q X

theorem belongs (h : Arithmetic κ) (g : Sound T) (inf : ℵ₀ ≤ a) (l : a < κ)
    (sm : #Q ≤ Order.succ a)
    {B : ∀ n, Set (Tag (S.prev n))} (sub : ∀ n, B n ⊆ selected S n)
    {x : Index (Order.succ a)} {b : Bool}
    {p : Outer S (rows S T) B Q X} (D : BranchDecisions (T a inf l (x,b)) p) :
    S.Active a (history inf x) := by
  by_cases onRow : ∃ n, S.prev n = a
  · obtain ⟨n,rfl⟩ := onRow
    apply sub n (a := (x,b))
    exact Classical.byContradiction fun e =>
      missing h (forest S T g) n (x,b) e sm p D
  have miss : ∀ n, S.width n ≠ Order.succ a :=
    fun n e => onRow ⟨n,Order.succ_injective e⟩
  exact (unselected h (forest S T g) inf (succ_lt S.singular l) miss sm
    ((g a inf l).split (x,b)) (singleCC (g a inf l) inf _) D).elim

theorem high (h : Arithmetic κ) (g : Sound T) (inf : ℵ₀ ≤ a) (l : a < κ)
    (sm : #Q ≤ Order.succ a) {x : Index (Order.succ a)} {b : Bool}
    {p : Total S T Q X} (D : BranchDecisions (T a inf l (x,b)) p) :
    S.Active a (history inf x) :=
  belongs h g inf l sm (fun _ => Subset.rfl) D

theorem ruledOut (h : Arithmetic κ) (g : Sound T) (sm : #Q ≤ S.width 0)
    {n : ℕ} {i : Tag (S.prev n)} {B : ∀ n, Set (Tag (S.prev n))}
    (e : i ∉ B n) {p : Outer S (rows S T) B Q X}
    (D : BranchDecisions (rows S T n i) p) : False :=
  missing h (forest S T g) n i e (sm.trans (S.increasing.monotone (Nat.zero_le _))) p D

theorem second (h : Arithmetic κ) (g : Sound T) (sm : #Q ≤ S.width 0)
    {n : ℕ} {i : Tag (S.prev n)} {p : Total S T Q X}
    (D : BranchDecisions (rows S T n i) p) (v : (rows S T n i).Node)
    (dec : D.D v.height v.val p) (inc : i ∈ (p.1 n).supp) :
    Compatible ((p.1 n).val i) v :=
  Classical.byContradiction fun bad =>
    noSecond h (forest S T g) n i (sm.trans (S.increasing.monotone (Nat.zero_le _)))
      p D v dec inc bad

end SingularProduct.Moving
end
