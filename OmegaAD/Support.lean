import OmegaAD.GroundCode

noncomputable section
namespace OmegaAD.Tree
open Pattern Logic Continuum Value Forcing
variable {P : Type} [Preorder P] {n : ℕ} {a b c d e : I}

/-- A tuple can repeat indices unless a separate strictness hypothesis
is present. Its support always discards repetitions. -/
def supp (v : Vec I n) : S := Finset.univ.image v

theorem mem_supp (v : Vec I n) (a : I) : a ∈ supp v ↔ ∃ j, v j = a := by
  simp [supp]

theorem supp_card {v : Vec I n} (h : StrictMono v) : (supp v).card = n := by
  rw [supp,Finset.card_image_of_injective _ h.injective,Finset.card_univ,Fintype.card_fin]

theorem four_supp (v : Vec I 4) : supp v = {v 0,v 1,v 2,v 3} := by
  rw [supp,show (Finset.univ : Finset (Fin 4)) = {0,1,2,3} by decide]
  simp

theorem at_four (v : Vec I 4) (W : Column) :
    W (supp v) ↔ Pattern.Q W (v 0) (v 1) (v 2) (v 3) := by
  rw [four_supp, Pattern.Q]
  apply iff_of_eq
  apply congrArg W
  ext x
  simp

theorem five_supp (v : Vec I 5) : supp v = {v 0,v 1,v 2,v 3,v 4} := by
  rw [supp,show (Finset.univ : Finset (Fin 5)) = {0,1,2,3,4} by decide]
  simp

theorem tag_bits (s : Table) (T : I → Ground) (f : Paint)
    (pos : 1 ≤ n) (sm : n ≤ 5) {v : Vec I n} (strict : StrictMono v) :
    tag (Forcing.check P (bits s T f)) v = const P (source s (supp v)) := by
  have rule₀ : Rule (source s) := rule_ground _ _ _
  have size := supp_card strict
  by_cases small : n ≤ 3
  · have hit := rule₀.small _ (Finset.card_pos.mp (size.symm ▸ pos)) (size.trans_le small)
    have h : tag (Forcing.check P (bits s T f)) v = ⊤ := by
      match n with
      | 0 | 1 | 2 | 3 => rfl
      | _+4 => omega
    rw [h]
    exact Value.ext fun _ => iff_of_true True.intro hit
  have h : n = 4 ∨ n = 5 := by omega
  rcases h with rfl|rfl
  · rw [at_four v (source s),tag]
    exact Value.ext fun _ => bit4 s T f (v 0) (v 1) (v 2) (v 3)
  · exact Value.ext fun _ => iff_of_false (fun z => z)
      fun h => (by decide : ¬(5 ≤ 4)) (size ▸ rule₀.bound _ h)

theorem tag_at {C : Forcing.Name P} (p : P) (pos : 1 ≤ n) (sm : n ≤ 5)
    {v : Vec I n} (strict : StrictMono v) :
    (tag C v).atCond p ↔ column C p (supp v) := by
  have size := supp_card strict
  by_cases small : n ≤ 3
  · have h : tag C v = ⊤ := by
      match n with
      | 0 | 1 | 2 | 3 => rfl
      | _+4 => omega
    rw [h]
    exact iff_of_true True.intro (Or.inl (size.trans_le small))
  have h : n = 4 ∨ n = 5 := by omega
  rcases h with rfl|rfl
  · rw [at_four v (column C p),tag]
    exact (reads C p) p le_rfl (v 0) (v 1) (v 2) (v 3) ⟨strict (by decide),strict (by decide),strict (by decide)⟩
  · exact iff_of_false (fun z => z) fun h =>
      (by decide : ¬(5 ≤ 4)) (size ▸ build_bound _ _ h)
end OmegaAD.Tree
