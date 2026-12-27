import SingularMeasureLimit
/-! A Boolean name for the lifted ultrafilter with exact membership on
arbitrary Boolean subsets, including subsets added by the forcing. -/
noncomputable section
open scoped Flypitch bSet
namespace Singular.LiftMeasure
open Continuum SmallName Internal Value Cardinal
variable {δ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P]
  (m : Measure δ) (small : #P < δ)
  {p : P} {x y : Obj P}

abbrev coords (δ : Cardinal.{0}) (P : Type) [Preorder P] [Nonempty P] :=
  SmallName.Coordinates.ord P δ.ord

def lifted (m : Measure δ) (small : #P < δ) : Obj P :=
  .mk (Carrier δ → Value P) (coords δ P).write (mean m small)

theorem power (f : Carrier δ → Value P) (p : P) :
    ((coords δ P).write f ∈ᴮ bSet.bv_powerset (ground P δ.ord)).atCond p := by
  rw [ground_eq]
  exact (coords δ P).power f p

theorem typed (h : (x ∈ᴮ lifted m small).atCond p) :
    (x ∈ᴮ bSet.bv_powerset (ground P δ.ord)).atCond p := by
  apply Value.regular
  intro q k
  obtain ⟨r,l,f,_,e⟩ := (raw_member ..).mp h q k
  exact ⟨r,l,mem_subst (eq_flip e) (eq_refl _ _) (power f _)⟩

theorem belongs (f : Carrier δ → Value P) (p : P) :
    ((coords δ P).write f ∈ᴮ lifted m small).atCond p ↔ (mean m small f).atCond p := by
  refine ⟨?_,fun h => entry_mem (lifted m small) f h⟩
  intro t
  apply Value.regular
  intro q k
  obtain ⟨r,l,g,h,e⟩ := (raw_member ..).mp t q k
  change Carrier δ → Value P at g
  refine ⟨r,l,respects m small (f := g) ?_ h⟩
  intro i s u a
  let A := coords δ P
  have b : (A.trace (A.write g) i).atCond s := by rw [A.trace_write]; exact a
  have c : (A.trace (A.write f) i).atCond s :=
    mem_subst (eq_refl _ _) (eq_flip (Value.down _ u e)) b
  rwa [A.trace_write] at c

theorem written (h : (x ∈ᴮ bSet.bv_powerset (ground P δ.ord)).atCond p) :
    (x =ᴮ (coords δ P).write ((coords δ P).trace x)).atCond p := by
  rw [← le_cone,bSet.mem_powerset_iff,le_cone,ground_eq] at h
  exact (coords δ P).reconstruct _ h (fun _ _ _ => Iff.rfl)

theorem readMeasure (h : (x ∈ᴮ bSet.bv_powerset (ground P δ.ord)).atCond p) :
    (x ∈ᴮ lifted m small).atCond p ↔ (mean m small ((coords δ P).trace x)).atCond p := by
  rw [← belongs]
  exact ⟨mem_subst (written h) (eq_refl _ _),mem_subst (eq_flip (written h)) (eq_refl _ _)⟩

theorem upward (s : (y ∈ᴮ bSet.bv_powerset (ground P δ.ord)).atCond p)
    (l : (x ⊆ᴮ y).atCond p) (h : (x ∈ᴮ lifted m small).atCond p) :
    (y ∈ᴮ lifted m small).atCond p := by
  rw [bSet.subset_unfold',all_at] at l
  apply (readMeasure m small s).mpr
  exact respects m small (fun i => (imp_at ..).mp (l _)) ((readMeasure m small (typed m small h)).mp h)

theorem onWrite (f : Carrier δ → Value P) :
    ((coords δ P).write f ∈ᴮ lifted m small) = mean m small f :=
  Value.ext (belongs m small f)

theorem everywhere :
    ((coords δ P).write (fun _ => ⊤) ∈ᴮ lifted m small) = ⊤ := by
  rw [onWrite,constMean]

theorem nowhere :
    ((coords δ P).write (fun _ => ⊥) ∈ᴮ lifted m small) = ⊥ := by
  rw [onWrite,constMean]

theorem single (x : Carrier δ) :
    ((coords δ P).write (fun i => Value.const P (i = x)) ∈ᴮ lifted m small) = ⊥ := by
  rw [onWrite,pointMean]

theorem complement (f : Carrier δ → Value P) :
    ((coords δ P).write (fun i => (f i)ᶜ) ∈ᴮ lifted m small) =
      ((coords δ P).write f ∈ᴮ lifted m small)ᶜ := by
  rw [onWrite,onWrite,compMean]

theorem intersection {J : Type} (b : #J < δ) (f : J → Carrier δ → Value P) :
    ((coords δ P).write (fun i => ⨅ j, f j i) ∈ᴮ lifted m small) =
      ⨅ j, ((coords δ P).write (f j) ∈ᴮ lifted m small) := by
  simp only [onWrite,infMean m small b]

end Singular.LiftMeasure
end
