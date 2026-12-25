import Continuum.ProjectedCopies

/-! # Positive tests for the two-step forcing and its further projections -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName Limits
open BooleanTest.Game (pick_at left_at right_at)

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

open BooleanTest Test
variable {B : Set Mu} {z w : V → Mu → Mu}

variable {t : V → Mu} {g : Kappa ↪ V} {i : Mu}

theorem positive_over (size : #V ≤ ℵ_ 2) (π : Projection P (A (V × Mu)))
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (tagged : ∀ v, t (g v) = i) (x : Kappa → Real P)
    (display : ∀ b c d, Distinct b c d → ∀ n, columns (x b) (x c) (x d) n =
      pull π (splitLabels t {g b,g c,g d} n)) (p : P) :
    NamedWitness i x p := by
  obtain ⟨r,eq⟩ := (Presented.presents_iff _ _).mp (Tags.represents i)
  refine ⟨PermutationAt.constant p r,?_⟩
  intro δ q _
  obtain ⟨e⟩ := palette ch δ
  refine ⟨q,le_rfl,_,paint_colors size π e g q,?_⟩
  intro s _ bad
  obtain ⟨a,z,inj,m,copy⟩ := projectedCopy size bad
  rw [eq] at copy
  have pref : PrefixColors (z ∘ g) δ (fun v => e (fun j => z (g v) j.val)) :=
    fun _ _ h j l => congrFun (e.injective h) ⟨j,l⟩
  exact excludes_mono (Tags.properG i) (Tags.avoid (Tags.represents i)) pref
    (fun _ _ _ => projectedFree size m inj tagged display) copy

def compose [Preorder R] {S : Type} [Preorder S]
    (π : Projection P R) (ρ : Projection R S) : Projection P S where
  proj := ρ.proj ∘ π.proj
  mono := ρ.mono.comp π.mono
  lift p s l := by
    obtain ⟨r,k,h⟩ := ρ.lift (π.proj p) s l
    obtain ⟨q,e,d⟩ := π.lift p r k
    exact ⟨q,e,(ρ.mono d).trans h⟩

abbrev CodingOrder (B : Set Mu) := Combined (splitLabels (tag B))

def displayed (π : Projection P (CodingOrder B)) (i : B) (v : Kappa) : Real P :=
  liftReal π (Combined.real (splitLabels (tag B)) (i,v))

theorem positive_after (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (π : Projection P (CodingOrder B)) (i : B) (p : P) :
    NamedWitness i.val (displayed π i) p := by
  let g : Kappa ↪ A.VertexSet B := ⟨fun v => (i,v),fun _ _ h => congrArg Prod.snd h⟩
  refine positive_over (Size.vertices B) (compose π (Combined.prior _)) ch
    (g := g) (t := tag B) (fun _ => rfl) _ ?_ p
  intro b c d h n
  have dist : Distinct (g b) (g c) (g d) :=
    ⟨g.injective.ne h.1,g.injective.ne h.2.1,g.injective.ne h.2.2⟩
  change Distinct (i,b) (i,c) (i,d) at dist
  unfold displayed
  rw [columns_pull,Combined.column _ _ _ _ dist]
  exact Value.ext fun _ => Iff.rfl

theorem test_positive (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (π : Projection P (CodingOrder B)) (i : Mu) (hi : i ∈ B) :
    BooleanTest.Eval.ordinalTest P i = ⊤ := by
  rw [Eval.remove_rep]
  apply Value.ext
  intro p
  refine iff_of_true ((Eval.test_at _).mpr ?_) trivial
  exact fun q _ => ⟨q,le_rfl,displayed π ⟨i,hi⟩,positive_after ch π ⟨i,hi⟩ q⟩

end Continuum.Iteration.Prescribe
end
