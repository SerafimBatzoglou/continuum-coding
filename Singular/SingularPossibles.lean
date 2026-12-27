import SingularCohenBound
import Mathlib.Data.Set.Card
/-! Stabilize finite sets of potential Cohen outcomes along the closed
coordinate, for every potential strengthening in the old forcing. -/
noncomputable section
namespace SingularProduct.Moving.Bound
open Continuum Cardinal Set
variable {I Y X P Q : Type} [Preorder P] [Preorder Q]
  {p : P} {q : Q} {c : Cohen X Bool}
  {f : I → Y → Value (P × Q × Cohen X Bool)} {μ : Cardinal.{0}}

def candidates (f : I → Y → Value (P × Q × Cohen X Bool)) (c : Cohen X Bool)
    (i : I) (n : ℕ) (p : P) (q : Q) :=
  {y : Y | ∃ d ≤ c, length d ≤ n ∧ (f i y).atCond (p,q,d)}

theorem mono {u : P} {v : Q} (l : u ≤ p) (k : v ≤ q) (i : I) (n : ℕ) :
    candidates f c i n p q ⊆ candidates f c i n u v := by
  rintro y ⟨d,a,b,t⟩
  exact ⟨d,a,b,(f i y).down (show (u,v,d) ≤ (p,q,d) from ⟨l,k,le_rfl⟩) t⟩

theorem finite (fn : Preparation.Batch.FunctionAt f (p,q,c)) (i : I) (n : ℕ)
    {u : P} {v : Q} (l : u ≤ p) (k : v ≤ q) :
    (candidates f c i n u v).Finite ∧ (candidates f c i n u v).ncard ≤ 2^n := by
  let D := candidates f c i n u v
  choose d dc sm h using fun y : D => y.property
  have b : #D ≤ ↑(2^n : ℕ) := by
    apply bound d sm
    rintro y z ⟨w,t,a⟩
    exact Subtype.ext (fn.single (u,v,w) ⟨l,k,t.trans (dc y)⟩ i _ _
      ((f i y.val).down (show (u,v,w) ≤ (u,v,d y) from ⟨le_rfl,le_rfl,t⟩) (h y))
      ((f i z.val).down (show (u,v,w) ≤ (u,v,d z) from ⟨le_rfl,le_rfl,a⟩) (h z)))
  have e : D.Finite := lt_aleph0_iff_set_finite.mp (b.trans_lt natCast_lt_aleph0)
  refine ⟨e,?_⟩
  let _ := e.fintype
  rw [mk_fintype] at b
  change D.ncard ≤ _
  rw [ncard_eq_toFinset_card',toFinset_card]
  exact Nat.cast_le.mp b

def stable (f : I → Y → Value (P × Q × Cohen X Bool)) (c : Cohen X Bool)
    (i : I) (n : ℕ) (p : P) (q : Q) :=
  ∀ u ≤ p, ∀ v ≤ q, candidates f c i n u v = candidates f c i n p q

theorem stableDown {u : P} {v : Q} {i : I} {n : ℕ} (d : stable f c i n p q)
    (l : u ≤ p) (k : v ≤ q) : stable f c i n u v :=
  fun _ h _ g => (d _ (h.trans l) _ (g.trans k)).trans (d _ l _ k).symm

theorem existsStable (fn : Preparation.Batch.FunctionAt f (p,q,c)) (i : I) (n : ℕ)
    {u : P} {v : Q} (l : u ≤ p) (k : v ≤ q) :
    ∃ x ≤ u, ∃ y ≤ v, stable f c i n x y := by
  classical
  have E : ∃ r : ℕ, ∃ x ≤ u, ∃ y ≤ v, 2^n - (candidates f c i n x y).ncard = r :=
    ⟨_,u,le_rfl,v,le_rfl,rfl⟩
  obtain ⟨x,h,y,g,e⟩ := Nat.find_spec E
  refine ⟨x,h,y,g,?_⟩
  intro z a w b
  have t := finite fn i n (a.trans (h.trans l)) (b.trans (g.trans k))
  apply Eq.symm
  apply Set.eq_of_subset_of_ncard_le (mono a b _ _) _ t.1
  have r : Nat.find E ≤ 2^n - (candidates f c i n z w).ncard :=
    Nat.find_min' E ⟨z,a.trans h,w,b.trans g,rfl⟩
  omega

theorem freeze (fn : Preparation.Batch.FunctionAt f (p,q,c))
    (inf : ℵ₀ ≤ μ) (cl : Through μ P) (si : #I ≤ μ) (sq : #Q ≤ μ) :
    ∃ t ≤ p, ∀ i n, ∀ v ≤ q, ∃ w ≤ v, stable f c i n t w := by
  let J := I × ℕ × ↥(Iic q)
  have b : #↥(Iic q) ≤ μ := (mk_le_of_injective Subtype.val_injective).trans sq
  have sz : #J ≤ μ := by
    simp only [J,mk_prod,lift_id,mk_nat]
    exact (mul_le_mul' si ((mul_le_mul' inf b).trans_eq (mul_eq_self inf))).trans_eq (mul_eq_self inf)
  let R (j : J) (t : P) := ∃ w ≤ j.2.2.val, stable f c j.1 j.2.1 t w
  have dense (j : J) (x : P) (a : x ≤ p) : ∃ y ≤ x, R j y :=
    existsStable fn _ _ a j.2.2.property
  have down (j : J) (x y : P) (a : y ≤ x) : R j x → R j y :=
    fun ⟨w,d,u⟩ => ⟨w,d,stableDown u a le_rfl⟩
  obtain ⟨t,l,r⟩ := meet cl inf sz p R dense down
  exact ⟨t,l,fun i n v k => r (i,n,⟨v,k⟩)⟩

end SingularProduct.Moving.Bound
end
