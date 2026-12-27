import SingularVariableForcing
/-! A disjoint family of finite binary conditions with at most n entries
has cardinal at most 2^n. The proof counts completions on a finite union. -/
noncomputable section
namespace SingularProduct.Moving.Bound
open Continuum Cardinal
variable {X I : Type} {n : ℕ}

def length (p : Cohen X Bool) := p.fin.toFinset.card

theorem pack [Fintype I] (p : I → Cohen X Bool)
    (small : ∀ i, length (p i) ≤ n)
    (dis : ∀ i j, Compatible (p i) (p j) → i = j) : Fintype.card I ≤ 2^n := by
  classical
  let U := Finset.univ.biUnion fun i => (p i).fin.toFinset
  have mem (i : I) (x : X) (h : x ∈ (p i).supp) : x ∈ U :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,(p i).fin.mem_toFinset.mpr h⟩
  let D := Fin (U.card - n)
  have space (i : I) : Nonempty (D ↪ ↥(U \ (p i).fin.toFinset)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,Fintype.card_coe]
    exact (Nat.sub_le_sub_left (small i) _).trans (Finset.le_card_sdiff _ _)
  let e (i : I) := Classical.choice (space i)
  let f (i : I) : D ↪ X := (e i).trans (Function.Embedding.subtype _)
  let bits (i : I) (g : D → Bool) (x : X) :=
    ((p i).val x).getD (Function.extend (f i) g (fun _ => false) x)
  let F (z : I × (D → Bool)) (x : U) := bits z.1 z.2 x.val
  have same (i : I) (g : D → Bool) (x : X) (h : x ∈ (p i).supp) :
      (p i).val x = some (bits i g x) := by
    change (p i).val x ≠ none at h
    unfold bits
    cases a : (p i).val x
    · exact (h a).elim
    · rfl
  have inj : Function.Injective F := by
    rintro ⟨i,g⟩ ⟨j,h⟩ z
    have ij : i = j := by
      apply dis
      apply Cohen.compat
      intro x a
      exact (same i g x a.1).trans ((congrArg some (congrFun z ⟨x,mem i x a.1⟩)).trans
        (same j h x a.2).symm)
    subst j
    refine Prod.ext rfl ?_
    funext d
    obtain ⟨u,b⟩ := Finset.mem_sdiff.mp (e i d).property
    have free : (p i).val (f i d) = none := by
      by_contra bad
      exact b ((p i).fin.mem_toFinset.mpr bad)
    have eq : bits i g (f i d) = bits i h (f i d) := congrFun z ⟨_,u⟩
    simpa only [bits,free,Option.getD_none,(f i).injective.extend_apply] using eq
  have a := Fintype.card_le_of_injective F inj
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    D,Fintype.card_fin] at a
  apply le_of_mul_le_mul_right _ (show 0 < 2^(U.card-n) from pow_pos (by decide) _)
  rw [← pow_add]
  exact a.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem bound (p : I → Cohen X Bool) (small : ∀ i, length (p i) ≤ n)
    (dis : ∀ i j, Compatible (p i) (p j) → i = j) :
    #I ≤ ↑(2^n : ℕ) := by
  by_contra! b
  have e : #(Fin (2^n+1)) ≤ #I := by
    rw [mk_fin,Nat.cast_add,Nat.cast_one]
    exact (show (↑(2^n : ℕ) : Cardinal.{0}) + 1 = Order.succ ↑(2^n : ℕ) from by
      rw [succ_natCast]).le.trans (Order.succ_le_iff.mpr b)
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp e
  have d := pack (fun i => p (f i)) (fun i => small _) (fun _ _ h => f.injective (dis _ _ h))
  rw [Fintype.card_fin] at d
  exact (Nat.not_succ_le_self _ d)

end SingularProduct.Moving.Bound
end
