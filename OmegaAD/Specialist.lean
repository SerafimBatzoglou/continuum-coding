import OmegaAD.Actual
import OmegaAD.Generic
import OmegaAD.Isomorphism
import OmegaAD.TowerLimit
import OmegaAD.LevelHit
import OmegaAD.Iteration

/-! The local iteration theorem hypotheses. Specialization at a
scheduled stage is chosen only when a normal Suslin tree has no
protected embedding. -/
noncomputable section
namespace OmegaAD.Spec
open Continuum Cardinal Value StationaryName OmegaAD.Tree OmegaAD.Selection
variable {A : Ground} {e : Table} {T : I → Ground}

def Simple (A : Ground) := ∀ (M : Model A) (p : M.pts),
  (∀ L : ℕ → M.Param, ∃ G, ∀ n, G ∈ M.system p (L n)) ∧
  ∃ L, ∀ G ∈ M.system p L, ∃ q : Cond A, ∀ r ∈ G, q ≤ r.val

theorem simple (A : Ground) : Simple A :=
  fun M p => ⟨Model.intersect p,M.parameter,fun _ h => Model.bound_all h.1 h.2⟩

def Towers (A : Ground) := ∀ M : Tower A, ∀ a, Tower.Chain M a → Tower.Result M a

structure Verified (e : Table) (T : I → Ground) (A : Ground) : Prop where
  density : #(Cond A) ≤ Forcing.Lambda
  specializes : ∃ c : Color (Cond A) 1, special (single (A.name (Cond A))) c = ⊤
  towers : Towers A
  simple : Simple A
  pic : Model.PIC A
  preserves : Forcing.Preserves (Cond A)
  simultaneous : ClosurePoints ℵ₁ (Cond A)
  distributive : Joint (Cond A)
  protectedTrees : Protected e T (Cond A)

theorem local_step (h : Sparse (A.name Unit)) (base : FS.GroundCC e T)
    (free : ∀ D : Roots T, source e D.support → Sparse (A.name D.Cond)) :
    Verified e T A :=
  ⟨size A,specializes A,fun _ _ => Tower.result,simple A,Model.isomorphism A,
    preserves (trivial_aux h),points (trivial_aux h),joint_order (trivial_aux h),
    fun D u => survives D (trivial_aux h) (tree_aux D (base D u) (free D u))⟩

theorem unit_protected (base : FS.GroundCC e T) : Protected e T Unit := by
  have g : Roots.Preserves e T Unit := by
    intro D ok t
    obtain ⟨i,j,n,w,l,m⟩ := base D ok (fun i => (t i).2)
    exact ⟨i,j,n,((),w),⟨le_rfl,l⟩,⟨le_rfl,m⟩⟩
  exact g.protectedTrees

theorem unit_points : ClosurePoints ℵ₁ Unit :=
  closure_of_chain regular_mu (fun _ => ⟨nat 0,inc (nat 0),(inc_higher _).ne,(),le_rfl,le_rfl⟩)

theorem specialist (as61 : AS61) (base : FS.GroundCC e T)
    (act : (active e T (A.name Unit)).atCond ()) : Verified e T A := by
  have eq : work e T (A.name Unit) = A.name Unit := by
    funext a x b y
    apply Value.ext
    rintro ⟨⟩
    exact and_iff_right act
  have h := work_sparse e T (A.name Unit)
  rw [eq] at h
  apply local_step h base
  intro D u
  have f := work_product as61 unit_points (unit_protected base) (A.name Unit) D u
  rw [eq] at f
  refine ⟨fun d => A.typed d,fun k v w => A.linear v w k,?_⟩
  intro z G d leg high line
  let F (a : I) (x : ℕ) (p : Unit × D.Cond) := G a x p.2
  apply f.noChain ((),z) F (fun _ _ _ _ l => d l.2) (fun _ _ _ => leg _ _ _)
  · intro q l i
    obtain ⟨r,k,a,j,x,m⟩ := high _ l.2 i
    exact ⟨((),r),⟨le_rfl,k⟩,a,j,x,m⟩
  exact fun _ k _ _ l _ _ v w => line _ k.2 _ _ l _ _ v w

end OmegaAD.Spec
