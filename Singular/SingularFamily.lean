import SingularFree
noncomputable section
namespace SingularProduct
open Continuum LevelTree Cardinal Set Shift
open Shift.Cut (embed)
variable {ρ θ : Cardinal.{0}} {L : LevelTree ρ} {I : Type}
    {r : I → L.Node} (c : ∀ i, Cut (r i)) (norm : L.Normal)

def family (i : I) := (c i).cone norm

def AllCones (θ : Cardinal.{0}) {ρ : Cardinal.{0}} (L : LevelTree ρ) :=
  ∀ {A : Type}, #A < θ → ∀ r : A → L.Node,
    (∀ i j, i ≠ j → Incompatible (r i) (r j)) → ConeCC r

theorem independent (sep : ∀ i j, i ≠ j → Incompatible (r i) (r j))
    (free : AllCones θ L) : Independent θ (family c norm) := by
  intro u sz x
  obtain ⟨i,j,ne,pair⟩ := free sz (fun a : u => r a.val)
    (fun a b d => sep _ _ (fun e => d (Subtype.ext e))) (mk_ord_toType ρ).ge
    (fun i a => embed (x i a)) (fun i a => Cut.below _)
  have co (a) : Compatible (x i a) (x j a) := Cut.pair.mp (pair a)
  choose z l k using co
  exact ⟨i,j,ne,z,l,k⟩

theorem twins (inf : ℵ₀ ≤ θ) (sep : ∀ i j, i ≠ j → Incompatible (r i) (r j))
    (free : AllCones θ L) (i : I) : Twin θ (family c norm) i := by
  classical
  intro u sz hi a b diff J big x y ok
  let s (j : u) : L.Node := if j.val = i then embed a else r j.val
  let roots : Option u → L.Node := fun
    | none => embed b
    | some j => s j
  have lt : #(Option u) < θ := by
    rw [mk_option]
    exact add_lt_of_lt inf sz (one_lt_aleph0.trans_le inf)
  have sub (j : u) : s j ≤ r j.val := by
    by_cases h : j.val = i
    · simp only [s,h,↓reduceIte]
      exact Cut.below _
    · simp [s,h]
  have away (j : u) : Incompatible (embed b) (s j) := by
    rintro ⟨z,l,k⟩
    by_cases h : j.val = i
    · simp only [s,h,↓reduceIte] at k
      exact diff (Cut.pair.mp ⟨z,k,l⟩)
    · exact sep i _ (Ne.symm h) ⟨z,l.trans (Cut.below b),k.trans (sub j)⟩
  have apart (j k : Option u) (ne : j ≠ k) : Incompatible (roots j) (roots k) := by
    rcases j with _|j <;> rcases k with _|k
    · exact (ne rfl).elim
    · exact away k
    · rintro ⟨z,l,m⟩
      exact away j ⟨z,m,l⟩
    · rintro ⟨z,l,m⟩
      exact sep j.val k.val (fun e => ne (congrArg some (Subtype.ext e)))
        ⟨z,l.trans (sub j),m.trans (sub k)⟩
  let nodes (t : J) : Option u → L.Node := fun
    | none => embed (y t)
    | some j => embed (x t j)
  have under (t : J) (o : Option u) : nodes t o ≤ roots o := by
    rcases o with _|⟨j,hj⟩
    · exact Cut.le.mpr (ok t).2
    · by_cases h : j = i
      · subst j
        simp only [nodes,roots,s,↓reduceIte]
        exact Cut.le.mpr ((ok t).1 hj)
      · simp only [nodes,roots,s,h,↓reduceIte]
        exact Cut.below _
  obtain ⟨t,v,ne,pair⟩ := free lt roots apart big nodes under
  have co (j) : Compatible (x t j) (x v j) := Cut.pair.mp (pair (some j))
  choose z l k using co
  exact ⟨t,v,ne,⟨z,l,k⟩,Cut.pair.mp (pair none)⟩
end SingularProduct
