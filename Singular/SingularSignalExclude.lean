import SingularSignalPositive

/-! # No named witness at an omitted key literal on the combined order -/

noncomputable section
namespace Continuum.Preparation.Batch.Arrays.AtFirst
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Prescribe SmallName Test
open BooleanTest.Game (left_at right_at pick_at)
variable {P R V I J X Y : Type} [Preorder P] [Preorder R] {p q : P}
    {ρ : Projection R P} {m : ℕ} {L : LabelsAt P V}

open Exclusion

open Function Sealing
variable {s : I → Set V} {idx : I → Domain} {a : I → P} {root : Set V}

open Iteration.Prescribe.Whole
open Continuum.Preparation.Colors (Slots support finite Trace trace small uniform left_pre right_pre)
variable {S : Type} {y : I → Set S} {o : Set S}

open Tags Presentation
variable {σ : Projection R (Order P Data)} {C : Rows m (Order P Data)}
    {F : Levels (Whole (codes (array P) C) X Y) R}

/-- Specialized from Continuum.MissingAdjustment.exclude. Only the
two pools and the countable decisions are used in this proof. -/
theorem exclude (low : NoLists P) (pools : Wide P)
    (cl : NoLists (Order P Data)) (wide : Wide (Order P Data)) (cp : CountPool (Order P Data))
    (cc : σ.QuotientCC (height 1)) (fix : FixedHead σ (onAll F))
    (x : Domain → Real R) {j : Index (height 1)} {b : Bool} (r : R)
    (miss : (lit (C.key j) b)ᶜ.atCond (σ.proj r)) :
    ¬ WitnessAt (tag j b) x r := by
  rintro ⟨τ,colors⟩
  obtain ⟨q,l,I,idx,a,_,o,D,_,list,_,β,many,sm,inj,sep,absent,_,bound⟩ :=
    named_delta cl cc wide cp fix x miss
  obtain ⟨v,k,d⟩ := σ.lift _ _ l
  obtain ⟨w,e,c,total,no⟩ := colors β v k
  obtain ⟨J,g,y,_,η,m,u,h,hits⟩ := color_decisions many wide fix ((σ.mono e).trans d) c total.total
  obtain ⟨t,z,ti,apart,below,⟨base,unif⟩,free⟩ := split_groups h pools low
    (fun i => sm (g i)) u (v := list ∘ g) (fun i => inj (g i))
    (fun i j => sep (g i) (g j)) absent
  let f : Slots (tag j b) ↪ Domain := ⟨(idx ∘ g) ∘ t,ti⟩
  have read (i) : F.read η (cone (atBase (codes (array P) C) z (u (t i)))) ≤
      cone w ⊓ c (f i) m := by
    exact (OrderHomClass.mono _ (enter (below i) _)).trans (hits _).2.2
  have cross : ∀ a a₁ a₂, Presentation.K (rep (tag j b)) a a₁ a₂ →
      ∀ n m k, ∀ p, σ.proj p ≤ z →
        (edgesAt x β (f (a,n)) (f (a₁,m)) (f (a₂,k))).atCond p := by
    intro a a₁ a₂ edge n m k
    obtain ⟨ab,ac,bc⟩ := Hub.proper _ _ _ _ edge
    have diff : Distinct (a,n) (a₁,m) (a₂,k) :=
      ⟨fun e => ab (congrArg Prod.fst e),fun e => ac (congrArg Prod.fst e),
        fun e => bc (congrArg Prod.fst e)⟩
    let l' := Exclusion.triple _ _ _ diff
    intro p e
    apply Value.regular
    intro a' d'
    obtain ⟨z',le,b⟩ := meet_three (fun i => below (l' i)) ((σ.mono d').trans e)
    obtain ⟨w,o,y⟩ := σ.lift a' z' le
    refine ⟨w,o,bound ((g ∘ t) ∘ l') (apart.sub l') z' (fun i =>
      (b i).trans (hits _).1) (fun v a' =>
        free v (a'.weaken ((array P).mono (le.trans ((σ.mono d').trans e)))) a a₁ a₂ edge n m k)
      w y⟩
  obtain ⟨p,l,copy⟩ := copy (edge := edgesAt x β) fix f unif z read cross
  exact no _ l (CopyName.compose τ (l.trans (e.trans k)) copy)

end Continuum.Preparation.Batch.Arrays.AtFirst
end
