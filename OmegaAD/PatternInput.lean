import OmegaAD.Tail

/-! External ground construction interface, separate from all forcing
and rigidity. The statement on strict tails records the branch-level
presentation in Abraham–Shelah §2.3, not just the words "Aronszajn tree". -/
noncomputable section
namespace OmegaAD.Tail
open Continuum Pattern Logic Cardinal Set

def PatternOK (su : Column) : Prop :=
  (∀ s : S, su s → s.Nonempty) ∧
  (∀ s t, s ⊆ t → s.Nonempty → su t → su s) ∧
  (∀ i : I, su {i})

def Free (su : Column) (U : Forest) :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (v : X → I), su (Finset.univ.image v) →
    ∀ (a : I) (x : X → ℕ), (∀ j, v j < a) → Function.Injective (fun j => (v j,x j)) →
    ∀ (Y : Type) (_ : ℵ₀ < #Y) (b : Y → I) (y : Y → X → ℕ), (∀ t, a < b t) →
    (∀ t j, (U (v j)).pred a (b t) (y t j) = x j) →
    ∃ s t, s ≠ t ∧ b s ≤ b t ∧ ∀ j, (U (v j)).pred (b s) (b t) (y t j) = y s j

def Colored (su : Column) (U : Forest) :=
  ∀ n : ℕ, 1 ≤ n → ∀ v : Vec I n, StrictMono v → ¬su (Tree.supp v) →
    ∃ f : I → Vec ℕ n → ℕ, ∀ a b, a < b → (∀ j, v j < a) → ∀ x y,
      (∀ j, (U (v j)).pred a b (y j) = x j) → f a x ≠ f b y

def AS22 : Prop :=
  ∀ D : I → Bits, Diamond D → ∀ su : Column, PatternOK su →
    ∃ U : Forest, Free su U ∧ Colored su U

def good (e : Table) (s : S) := s.Nonempty ∧ source e s

theorem good_ok (e : Table) : PatternOK (good e) := by
  have r : Rule (source e) := rule_ground _ _ _
  exact ⟨fun _ h => h.1,fun _ _ l n h => ⟨n,r.down l n h.2⟩,
    fun i => ⟨Finset.singleton_nonempty _,r.small _ (Finset.singleton_nonempty i) (by simp)⟩⟩

theorem bound {X : Type} [Finite X] (v : X → I) : ∃ a, ∀ x, v x < a :=
  smallBound (mk_le_aleph0.trans_lt aleph0_lt_aleph_one) v

variable {e : Table} {U : Forest}

theorem paint (h : Colored (good e) U) : ∃ f, Tree.Paints e (trees U) f := by
  classical
  have f (n : ℕ) (v : Vec I n) : ∃ g : I → Vec ℕ n → ℕ,
      1 ≤ n → n ≤ 5 → StrictMono v → ¬source e (Tree.supp v) →
      ∀ a x b y, (∀ j, (trees U (v j)).below a (x j) b (y j)) → g a x ≠ g b y := by
    by_cases t : 1 ≤ n ∧ StrictMono v ∧ ¬source e (Tree.supp v)
    · obtain ⟨a,m⟩ := bound v
      obtain ⟨c,w⟩ := h n t.1 v t.2.1 (fun b => t.2.2 b.2)
      obtain ⟨d⟩ : Nonempty (Iio a ↪ ℕ) := (le_def _ _).mp
        ((lt_aleph_one_iff.mp (Index.small a)).trans_eq mk_nat.symm)
      refine ⟨fun i x => if l : i < a then 2 * d ⟨i,l⟩ else 2 * c i x + 1,?_⟩
      intro _ _ _ _ i x k y ed eq
      have ik := ((trees U _).typed (ed ⟨0,t.1⟩)).1
      dsimp only at eq
      split at eq <;> rename_i l <;> split at eq <;> rename_i p
      · have di : d ⟨i,l⟩ = d ⟨k,p⟩ := by omega
        exact ik.ne (congrArg Subtype.val (d.injective di))
      · omega
      · omega
      · have u (j) := (m j).trans_le (le_of_not_gt l)
        exact w i k ik u x y (fun j => ((tail (u j)).mp (ed j)).2) (by omega)
    · exact ⟨fun _ _ => 0,fun p _ s b => (t ⟨p,s,b⟩).elim⟩
  choose g hg using f
  exact ⟨g,fun n a b v => hg n v a b⟩

end OmegaAD.Tail
