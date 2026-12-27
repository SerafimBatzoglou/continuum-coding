import SingularBranch
import SingularReflection
noncomputable section
namespace SingularProduct
open Continuum LevelTree Cardinal Set Ordinal
variable {T : Trees} {n : ℕ} {i : Labels n} {p : All T}

theorem exactNode (h : Arithmetic) (g : Forest T) (norm : (T n i).Normal)
    (side : bit T i.1.val i.2 p) (D : BranchDecisions (T n i) p) (m : Internal D)
    (q : All T) (l : q ≤ p) (k x : Index (ht n)) :
    D.D k x q ↔ Test T n i k x q := by
  obtain ⟨v,_,hv⟩ := m k x
  constructor
  · intro d
    let b : (T n i).Node := ⟨x,k,D.level d⟩
    refine ⟨D.level d,?_⟩
    intro r u
    obtain ⟨s,z,a,e,t⟩ := reachesNode norm k (bitDown _ _ _ r (u.trans l) side)
    have d' := (hv s).mpr (v.down (z.trans u) ((hv q).mp d))
    have eq := agrees h g D s (z.trans (u.trans l)) a b e t d'
    rw [eq] at t
    exact ⟨s,z,t⟩
  · rintro ⟨hx,yes⟩
    apply (hv q).mpr
    apply v.regular
    intro r u
    obtain ⟨s,z,t⟩ := yes r u
    obtain ⟨w,f,y,d⟩ := D.dense k s (z.trans (u.trans l))
    have eq := agrees h g D w (f.trans (z.trans (u.trans l)))
      ⟨x,k,hx⟩ ⟨y,k,D.level d⟩ rfl (extendsChosen f t) d
    have e : x = y := congrArg Node.val eq
    exact ⟨w,f.trans z,(hv w).mp (e.symm ▸ d)⟩

def Exact (T : Trees) :=
  ∀ n i (p : All T) (b : Bool), bit T i.1.val b p →
    ((∃ D : BranchDecisions (T n i) p, Internal D) ↔ i.2 = b) ∧
    ∀ D : BranchDecisions (T n i) p, Internal D →
      ∀ q ≤ p, ∀ k x, D.D k x q ↔ Test T n i k x q

theorem exactBranches (h : Arithmetic) (g : Forest T) (norm : ∀ n i, (T n i).Normal) :
    Exact T := by
  intro n i p b side
  refine ⟨exactSide h g (norm n i) b side,?_⟩
  intro D m
  have e := chosenOnly h g D m b side
  subst b
  exact exactNode h g (norm n i) side D m

theorem nonempty (T : Trees) : Nonempty (All T) := by
  have row (m) : Nonempty (Row T (fun _ => univ) m) := by
    obtain ⟨a⟩ := Index.nonempty (htReg m).unct.le
    choose x h using fun i => (T m i).onto a
    refine ⟨⟨∅,empty_subset _,?_,fun i => ⟨_,a,h i⟩⟩⟩
    rw [mk_eq_zero _]
    exact aleph0_pos.trans (widthInf m)
  exact ⟨(fun m => Classical.choice (row m),⊤)⟩

/-- Existence of an actual nonempty full product with exact internal
    branches after the Cohen choices, for one family and all deletions. -/
theorem realization (h : Arithmetic) (src : FreeInput) :
    ∃ T : Trees, Forest T ∧ (∀ n i, (T n i).Normal) ∧ Nonempty (All T) ∧
      (∀ B, RegularIn (ℵ_ (ω+1)) (Full (Row T B))) ∧ Exact T := by
  obtain ⟨T,g,norm,reg⟩ := fromFree h src
  exact ⟨T,g,norm,nonempty T,fun B => (reg B).1,exactBranches h g norm⟩
end SingularProduct
