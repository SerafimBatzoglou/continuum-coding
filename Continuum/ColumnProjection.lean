import Continuum.ProjectedOrdinals

/-! # Absolute column witnesses from named enumerations -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {i j n : ℕ}

open Iteration.Final (Same reads reads_iff)
open BooleanTest (lit)
variable {J : Type} {p q : P}

open BooleanTest StationaryName
variable {R : Type} [Preorder R] {π : Projection R P} {r : R}

open Set
variable {a : I} {b : J}


open FiniteHeight.Values (Jech615 RealizesRelation FoundedAt ExtensionalAt downSequence)
variable {E : Index κ → I → Value P} {u v w : Index κ}

variable [Nonempty P] [LinearOrder I] {g : Iio u → Obj P} {α β : Ordinal.{0}}


def moveEnum (π : Projection R P) (E : Index κ → I → Value P) :=
  fun a i => pull π (E a i)

omit [Nonempty P] in
theorem induced_pull (π : Projection R P) (E : Index κ → I → Value P) (i j : Iio u) :
    induced (moveEnum π E) u i j = pull π (induced E u i j) := by
  rw [induced,induced,pull_join]
  apply iSup_congr
  intro x
  rw [pull_join]
  apply iSup_congr
  intro y
  exact Value.ext (fun _ => Iff.rfl)

variable [Nonempty R]

theorem HasType.lift (π : Projection R P) (h : HasType E u α (π.proj r)) :
    HasType (moveEnum π E) u α r := by
  obtain ⟨g,t,m⟩ := h
  choose f a using fun i => carry π α (g i)
  have e := carry_range a m
  have mem (i : Iio u) (q : R) (d : q ≤ r) :
      (g i ∈ᴮ ground P α).atCond (π.proj q) :=
    mem_subst (eq_refl _ _) (Value.down _ (π.mono d) m) (family_entry g i _)
  refine ⟨f,⟨?_,?_,?_⟩,e⟩
  · intro i j q l b
    obtain ⟨s,k,c⟩ := (a i).reflect (a j) (mem i q l) (mem j q l) b
    exact t.inj i j _ (π.mono (k.trans l)) c
  · intro x y q l b c
    have eq := Value.down _ l e
    exact mem_subst (eq_refl _ _) (eq_flip eq)
      (ground_transitive α r x y q l (mem_subst (eq_refl _ _) eq b) c)
  · intro i j q l
    rw [induced_pull]
    exact (t.rel i j (π.proj q) (π.mono l)).trans ((a i).link (a j) (mem _ q l) (mem _ q l))

end Continuum.Preparation.Batch
end
