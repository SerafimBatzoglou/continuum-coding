import SingularSignalPools
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Prescription
open Continuum Cardinal Value Set Preparation Preparation.Batch
open BooleanTest StationaryName Iteration.Prescribe
open Preparation.Batch.Arrays
local notation "height" => Continuum.Preparation.Batch.height
local notation "Ix" => Continuum.Index
variable {P R V I J X Y : Type} [Preorder P] [Preorder R] {p q : P}
    {ρ : Projection R P} {m : ℕ}
    {ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁}

open SmallName Test
theorem agreeTest (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (P : Type) [Preorder P] (i : Mu) :
    Arrays.test P i = BooleanTest.Eval.test P i := by
  rw [← Arrays.literal_adjusted,← BooleanTest.Eval.remove_rep,← BooleanTest.literal_eq]
  unfold Arrays.Domain
  rw [second ch]

theorem agreeLabels (size : #V ≤ ℵ_ 2) (t : V → Mu) {x y z : V}
    (d : Distinct x y z) (n : ℕ) :
    localLabels t {x,y,z} n = splitLabels t {x,y,z} n := by
  apply Value.ext
  intro a
  constructor
  · intro h b k
    obtain ⟨r,l,e⟩ := h b k
    exact ⟨r,l,fun u i m => e u i.injOn m⟩
  intro h
  apply Value.regular
  intro b l
  obtain ⟨r,k,e⟩ := h b l
  obtain ⟨u,g,m⟩ := completeRows size r
  obtain ⟨s,y,j⟩ := Arrays.value t d m g.injOn
  exact ⟨s,y.trans k,(j s le_rfl n).mpr (e u g m)⟩

theorem requested (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (π : Projection P (A Arrays.Data)) (t : Batch.Rows m P)
    (ρ : Projection R (Combined (codes π t))) (j : Ix (height 1)) (d : Bool) :
    pull (compose ρ (Combined.prior _)) (lit (t.key j) d) ≤
      BooleanTest.Eval.test R (Arrays.tag j d) := by
  have cap : #Kappa ≤ #(Ix (height 2)) := by
    rw [second ch]
  obtain ⟨e⟩ := (le_def _ _).mp cap
  let g : Kappa ↪ Vertices :=
    ⟨fun y => (j,e y),fun _ _ h => e.injective (congrArg Prod.snd h)⟩
  let u := fun _ : Vertices => Arrays.tag j d
  let z := fun v => liftReal ρ (Combined.real (codes π t) (g v))
  let δ := compose ρ (Combined.prior _)
  intro p h
  apply (BooleanTest.Eval.test_at _).mpr
  refine fun q l => ⟨q,le_rfl,z,Preparation.positive_on (vertices ch) (compose δ π) ch
    (g := g) (u := u) (fun _ => rfl) (Value.down (pull δ (lit (t.key j) d)) l h) ?_⟩
  intro r k c f b dist n
  have D : Distinct (g c) (g f) (g b) :=
    ⟨g.injective.ne dist.1,g.injective.ne dist.2.1,g.injective.ne dist.2.2⟩
  unfold z
  rw [columns_pull,Combined.column _ _ _ _ D,← agreeLabels (vertices ch) u D n]
  apply codes_at (p := δ.proj r) (π := π) (t := t) (f := u)
  intro v m
  simp only [mem_insert_iff,mem_singleton_iff] at m
  rcases m with rfl|rfl|rfl <;> exact Arrays.marked_at.mpr ⟨d,rfl,k⟩

end Singular.Signal.Prescription
end
