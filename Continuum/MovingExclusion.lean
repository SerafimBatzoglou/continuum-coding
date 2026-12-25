import Continuum.ColorReading

/-! # No witness for an omitted key literal in the composed extension -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value Sealing
variable {P R V I J X Y : Type} [Preorder P] [Preorder R]
    {s : I → Set V} {idx : I → Kappa} {a : I → P} {root : Set V} {p : P}

open Function

open Iteration.Prescribe (Raw)


open Iteration.Prescribe SmallName BooleanTest Test
open Iteration.Prescribe.Whole

open FiniteHeight.Tower.Eval
variable {D : Type} {C : Cells 1 P} {π : Projection P ArrayOrder}

variable {L : LabelsAt P V} {ρ : Projection R P} {E : EventualMaps (Whole L X Y) R}

open FiniteHeight (Points)

open Colors Tags Exclusion
variable {H : Type} [Preorder H] {F : Levels (Whole (keyLabels π C) X Y) R}

theorem exclude_key (cl : ShortClosed ℵ₁ P) (cc : ρ.QuotientCC ℵ₁)
    (A : Arithmetic ℵ₁ (ℵ_ 2)) (fac : Factors (ℵ_ 2) P) (B : ArrayFactor π H)
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (fix : FixedHead ρ (onAll F))
    (x : Kappa → Real R) {j : Points 1} {b : Bool} (r : R)
    (miss : (lit (keyName C j) b)ᶜ.atCond (ρ.proj r)) :
    ¬ NamedWitness (addressTag j b) x r := by
  rintro ⟨τ,colors⟩
  obtain ⟨q,l,I,idx,a,s,o,D,_,list,tag,β,many,sm,inj,sep,absent,_,bound⟩ :=
    named_delta cl cc A fac ch fix x miss
  obtain ⟨v,k,d⟩ := ρ.lift _ _ l
  obtain ⟨w,e,c,total,no⟩ := colors β v k
  obtain ⟨J,g,y,_,η,m,u,h,hits⟩ := paint many A fac fix ((ρ.mono e).trans d) c total.1
  obtain ⟨t,z,ti,apart,below,⟨base,unif⟩,free⟩ := split_groups h A B ch
    (fun i => sm (g i)) u (v := list ∘ g) (fun i => inj (g i))
    (fun i j => sep (g i) (g j)) absent
  let f : Slots (addressTag j b) ↪ Kappa := ⟨(idx ∘ g) ∘ t,ti⟩
  have read (i) : F.read η (cone (atBase (keyLabels π C) z (u (t i)))) ≤
      cone w ⊓ c (f i) m := by
    have sub : atBase (keyLabels π C) z (u (t i)) ≤ atBase (keyLabels π C) (y (t i)) (u (t i)) :=
      Whole.below (below i) le_rfl
    exact (OrderHomClass.mono _ (cone_below sub)).trans (hits _).2.2
  have cross : ∀ a a₁ a₂, Presentation.K (rep (addressTag j b)) a a₁ a₂ →
      ∀ n m k, ∀ p, ρ.proj p ≤ z →
        (edges x β (f (a,n)) (f (a₁,m)) (f (a₂,k))).atCond p := by
    intro a a₁ a₂ edge n m k
    obtain ⟨ab,ac,bc⟩ := Hub.proper _ _ _ _ edge
    have diff : Distinct (a,n) (a₁,m) (a₂,k) :=
      ⟨fun e => ab (congrArg Prod.fst e),fun e => ac (congrArg Prod.fst e),
        fun e => bc (congrArg Prod.fst e)⟩
    let l' := triple _ _ _ diff
    refine bound ((g ∘ t) ∘ l') (apart.sub l') z (fun i =>
      (below (l' i)).trans (hits _).1) (fun v a' => free v a' a a₁ a₂ edge n m k)
  obtain ⟨p,l,copy⟩ := Colors.copy (edge := edges x β) fix f unif z read cross
  exact no _ l (NamedCopy.compose τ (l.trans (e.trans k)) copy)

theorem key_upper (cl : ShortClosed ℵ₁ P) (cc : ρ.QuotientCC ℵ₁)
    (A : Arithmetic ℵ₁ (ℵ_ 2)) (fac : Factors (ℵ_ 2) P) (B : ArrayFactor π H)
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (fix : FixedHead ρ (onAll F))
    (j : Points 1) (b : Bool) :
    BooleanTest.Eval.test R (addressTag j b) ≤ lit (keyName (pullCells ρ C) j) b := by
  rw [lit_lift]
  intro r h
  change (lit (keyName C j) b).atCond (ρ.proj r)
  apply Value.regular
  intro p l
  by_contra! bad
  obtain ⟨s,k,g⟩ := ρ.lift _ _ l
  obtain ⟨t,d,x,v⟩ := (BooleanTest.Eval.test_at _).mp h s k
  exact exclude_key cl cc A fac B ch fix x t
    (fun _ e => bad _ (e.trans ((ρ.mono d).trans g))) v

end Continuum.Preparation
end
