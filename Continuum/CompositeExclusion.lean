import Continuum.ColorLevel
import Continuum.CompositeFormula

/-! # Exclude every omitted index in the original universe on the composed order -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

open BooleanTest Test
variable {B : Set Mu} {z w : V → Mu → Mu}

open Preparation Exclusion
variable {X Y : Type} [Preorder R] {π : Projection R P}
variable {L : LabelsAt P V}

variable (E : LocalLevels B X Y R)
open Tags

include E

theorem LocalLevels.exclude (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    {j : Mu} (miss : j ∉ B) (x : Kappa → Real R) (p : R) :
    ¬ NamedWitness j x p := by
  rintro ⟨F,colors⟩
  obtain ⟨I,f,c,q,β,_,same,⟨u,l,many⟩,bound⟩ := E.delta ch x (E.π.proj p)
  obtain ⟨r,k,d⟩ := E.π.lift p u l
  obtain ⟨s,a,h,total,avoid⟩ := colors β r k
  obtain ⟨J,g,η,v,t,base,big,uniform,below,under,dec⟩ :=
    E.color ch f q (many _ ((E.π.mono a).trans d)) h total.1
  obtain ⟨i⟩ := mk_ne_zero_iff.mp ((aleph0_pos.trans aleph0_lt_aleph_one).trans big).ne'
  let positions (y : J) := c.list (g y)
  let labels (l : c.L) := tag B (positions i l)
  have absent (l : c.L) : j ≠ labels l :=
    fun e => miss (e.symm ▸ (positions i l).1.property)
  obtain ⟨Y,w,le,free⟩ := A.groups ch big (fun y => (t y).1.1.first) positions
    (fun _ => c.list_inj _) (fun _ _ ne _ => c.list_disjoint (g.injective.ne ne))
    j labels absent
  have hits : ∀ b b₁ b₂, Presentation.K (rep j) b b₁ b₂ → ∀ n m k, ∀ y, E.π.proj y ≤ w →
      (edges x β (f (g (Y (b,n)))) (f (g (Y (b₁,m)))) (f (g (Y (b₂,k))))).atCond y := by
    intro b b₁ b₂ edge n m k
    obtain ⟨ab,ac,bc⟩ := Hub.proper _ _ _ _ edge
    have diff : Distinct (g (Y (b,n))) (g (Y (b₁,m))) (g (Y (b₂,k))) :=
      ⟨g.injective.ne (Y.injective.ne fun e => ab (congrArg Prod.fst e)),
       g.injective.ne (Y.injective.ne fun e => ac (congrArg Prod.fst e)),
       g.injective.ne (Y.injective.ne fun e => bc (congrArg Prod.fst e))⟩
    refine bound (triple _ _ _ diff) w ?_ ?_
    · intro z
      have step (y) := (le y).trans (below _)
      have z' : z = 0 ∨ z = 1 ∨ z = 2 := by omega
      rcases z' with rfl|rfl|rfl
      · exact step (b,n)
      · exact step (b₁,m)
      · exact step (b₂,k)
    · intro z fit l
      have h := free z fit b b₁ b₂ edge n m k l
      unfold labels positions at h
      rw [same (g i) (g (Y (b,n))) l] at h
      exact h
  obtain ⟨y,e,copy⟩ := E.useRows (edge := edges x β) (g.trans f) uniform dec Y w le
    ((le (Hub.c,0)).trans (under _)) hits
  exact avoid _ e (NamedCopy.compose F (e.trans (a.trans k)) copy)

theorem LocalLevels.exact [Nonempty R] (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (ρ : Projection R (CodingOrder B)) : UniformAt B R := by
  intro χ hχ i
  rw [SmallName.Compiled.test_eq_of_bound E.cc.collects hχ,Eval.remove_rep]
  apply Eval.exact_value
  intro p
  constructor
  · rintro ⟨x,h⟩
    exact by_contra fun no => E.exclude ch no x p h
  · intro hi
    exact ⟨_,positive_after ch ρ ⟨i,hi⟩ p⟩

end Continuum.Iteration.Prescribe
end
