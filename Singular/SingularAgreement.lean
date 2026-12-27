import SingularOldSubsets
/-! No fixed family of small comparison sets can guarantee agreement at a
singular of countable cofinality, even for an involutive change of indexing. -/
noncomputable section
namespace Singular.Obstructions
open Continuum Cardinal Set SingularProduct
variable {X I : Type}

theorem swapLists (u v : ℕ ↪ X) (d : ∀ i j, u i ≠ v j) :
    ∃ π : Equiv.Perm X, Function.Involutive π ∧ ∀ i, π (u i) = v i := by
  classical
  let f (x : X) := if h : ∃ i, u i = x then v h.choose
    else if h : ∃ i, v i = x then u h.choose else x
  have l (i : ℕ) : f (u i) = v i := by
    have h : ∃ j, u j = u i := ⟨_,rfl⟩
    simp only [f,dite_eq_left h,u.injective h.choose_spec]
  have r (i : ℕ) : f (v i) = u i := by
    have h : ∃ j, v j = v i := ⟨_,rfl⟩
    have n : ¬∃ j, u j = v i := fun ⟨j,e⟩ => d j i e
    simp only [f,dite_eq_right n,dite_eq_left h,v.injective h.choose_spec]
  have t : Function.Involutive f := by
    intro x
    by_cases a : ∃ i, u i = x
    · obtain ⟨i,rfl⟩ := a
      rw [l,r]
    by_cases b : ∃ i, v i = x
    · obtain ⟨i,rfl⟩ := b
      rw [r,l]
    simp only [f,dite_eq_right a,dite_eq_right b]
  exact ⟨⟨f,f,t,t⟩,t,l⟩

theorem avoids (μ : ℕ → Cardinal.{0}) (inf : ∀ n, ℵ₀ ≤ μ n)
    (sm : ∀ n, μ n < #X) (cof : ∀ a < #X, ∃ n, a < μ n)
    (u : ℕ ↪ X) (F : I → Set X) (size : #I ≤ #X) (small : ∀ i, #(F i) < #X) :
    ∃ v : ℕ ↪ X, (∀ i j, u i ≠ v j) ∧ ∀ i, ∃ n, v n ∉ F i := by
  obtain ⟨e⟩ : Nonempty (I ↪ Continuum.Index (#X)) :=
    (le_def _ _).mp (size.trans_eq (mk_ord_toType _).symm)
  let J (n : ℕ) := {i : I // Continuum.Index.rank (e i) < (μ n).ord ∧ #(F i) ≤ μ n}
  have cap (n : ℕ) : #(J n) ≤ μ n := by
    let g (i : J n) : Continuum.Index (μ n) := Continuum.Index.ofOrd _ i.property.1
    have inj : Function.Injective g := by
      intro i j eq
      have le := congrArg Continuum.Index.rank eq
      simp only [g,Continuum.Index.rank_ofOrd] at le
      exact Subtype.ext (e.injective (Continuum.Index.rank_inj le))
    exact (mk_le_of_injective inj).trans_eq (mk_ord_toType _)
  let bad (n : ℕ) := range u ∪ ⋃ j : J n, F j.val
  have B (n : ℕ) : #(bad n) < #X := by
    have a : #(range u) ≤ μ n := mk_range_le.trans (mk_nat.le.trans (inf n))
    have b : #(⋃ j : J n, F j.val) ≤ μ n := (mk_iUnion_le _).trans
      ((mul_le_mul' (cap n) (ciSup_le' fun j => j.property.2)).trans_eq (mul_eq_self (inf n)))
    exact (mk_union_le _ _).trans_lt (((add_le_add a b).trans_eq
      (Cardinal.add_eq_self (inf n))).trans_lt (sm n))
  have h : #(ℕ × X) ≤ #X := by
    have t := (inf 0).trans (sm 0).le
    simp only [mk_prod,lift_id,mk_nat]
    exact (mul_le_mul' t le_rfl).trans_eq (mul_eq_self t)
  obtain ⟨p⟩ := (le_def _ _).mp h
  have pick (n : ℕ) : ∃ x, p (n,x) ∉ bad n := by
    by_contra! b
    let f (x : X) : bad n := ⟨_,b x⟩
    have inj : Function.Injective f := fun _ _ eq =>
      (Prod.mk.inj (p.injective (congrArg Subtype.val eq))).2
    exact (B n).not_ge (mk_le_of_injective inj)
  choose x a using pick
  let v : ℕ ↪ X := ⟨fun n => p (n,x n),fun _ _ eq => (Prod.mk.inj (p.injective eq)).1⟩
  refine ⟨v,fun i j t => a j (Or.inl ⟨_,t⟩),?_⟩
  intro i
  obtain ⟨n,l⟩ := cof _ (max_lt (lt_ord.mp (Continuum.Index.rank_lt (e i))) (small i))
  obtain ⟨l,k⟩ := max_lt_iff.mp l
  let j : J n := ⟨i,lt_ord.mpr l,k.le⟩
  exact ⟨n,fun m => a n (Or.inr (mem_iUnion.mpr ⟨j,m⟩))⟩

theorem disagreement (μ : ℕ → Cardinal.{0}) (inf : ∀ n, ℵ₀ ≤ μ n)
    (sm : ∀ n, μ n < #X) (cof : ∀ a < #X, ∃ n, a < μ n)
    (u : ℕ ↪ X) (F : I → Set X) (size : #I ≤ #X) (small : ∀ i, #(F i) < #X) :
    ∃ π : Equiv.Perm X, Function.Involutive π ∧
      ∀ i, range u ⊆ F i → ∀ {Y : Type}, ∀ e : X ↪ Y, e '' F i ≠ (e ∘ π) '' F i := by
  obtain ⟨v,d,k⟩ := avoids μ inf sm cof u F size small
  obtain ⟨π,a,b⟩ := swapLists u v d
  refine ⟨π,a,?_⟩
  intro i m Y e eq
  obtain ⟨n,l⟩ := k i
  have t : e (v n) ∈ e '' F i := by rw [eq]; exact ⟨_,m ⟨n,rfl⟩,congrArg e (b n)⟩
  obtain ⟨z,g,j⟩ := t
  exact l (e.injective j ▸ g)

theorem noCofinal (μ : ℕ → Cardinal.{0}) (inf : ∀ n, ℵ₀ ≤ μ n)
    (sm : ∀ n, μ n < #X) (cof : ∀ a < #X, ∃ n, a < μ n)
    (F : I → Set X) (size : #I ≤ #X) (small : ∀ i, #(F i) < #X) :
    ∃ A : Set X, #A = ℵ₀ ∧ ∀ i, ¬A ⊆ F i := by
  obtain ⟨u⟩ : Nonempty (ℕ ↪ X) :=
    (le_def _ _).mp (mk_nat.le.trans ((inf 0).trans (sm 0).le))
  obtain ⟨v,_,b⟩ := avoids μ inf sm cof u F size small
  refine ⟨range v,by simpa only [lift_id,mk_nat] using mk_range_eq_of_injective v.injective,?_⟩
  intro i sub
  obtain ⟨n,t⟩ := b i
  exact t (sub ⟨n,rfl⟩)

theorem firstSingular (eq : #X = K)
    (u : ℕ ↪ X) (F : I → Set X) (size : #I ≤ K) (small : ∀ i, #(F i) < K) :
    ∃ π : Equiv.Perm X, Function.Involutive π ∧
      ∀ i, range u ⊆ F i → ∀ {Y : Type}, ∀ e : X ↪ Y, e '' F i ≠ (e ∘ π) '' F i := by
  apply disagreement ht (fun n => aleph0_le_aleph _) _ _ u F
  all_goals rw [eq]
  · exact size
  · exact small
  · exact fun n => Order.succ_le_iff.mp (Rows.limit n)
  · exact cofinal

end Singular.Obstructions
end
