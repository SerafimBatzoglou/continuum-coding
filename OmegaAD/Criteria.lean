import OmegaAD.InnerSparse
import OmegaAD.Presented

/-! Match the named inner nonexistence hypotheses to the ordinary
local theorem, using exactly its current-universe input. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Value Set OmegaAD.Tree OmegaAD.Selection

variable {a : Value Unit} {U : Ground} {Q : Type} [Preorder Q]

theorem current_sparse (m : a.atCond ()) (b : InnerSparse a (U.name Unit) Q) :
    Sparse (U.name Q) := by
  refine ⟨fun k => U.typed k,fun k g w => U.linear g w k,?_⟩
  intro p D up legit high line
  apply b () m p (fun i x z => const Unit (D i x z))
  refine ⟨fun _ _ _ _ k _ _ => up k,fun _ _ _ _ _ => legit _ _ _,?_,
    fun _ _ _ k _ _ l _ _ => line _ k _ _ l _ _⟩
  intro z k i _ _
  obtain ⟨w,l,j,t,x,v⟩ := high z k i
  exact ⟨(),le_rfl,w,l,j,t,x,v⟩

def UniversalTest : Prop :=
  ∀ {e : Table} {T : I → Ground}, FS.GroundCC e T →
  ∀ {a : Value Unit} {r : Rel Unit}, a ≤ Rel.normal r →
  InnerSparse a r Unit → (∀ D : Roots T, source e D.support → InnerSparse a r D.Cond) →
  ∀ {X Y : Type} (d : Reading X Y), d.Full →
    (¬a.atCond () ∧ ∀ x y, d.le a r x y) ∨
    (a.atCond () ∧ ∃ U : Ground, U.name Unit = r ∧ Spec.Verified e T U ∧
      Presents U (Option X) (d.le a r) none (fun x => interprets U (x.map d.sheet)) ∧
      Nonempty (Exact U (Option X) (d.le a r) none))

theorem test : UniversalTest := by
  intro e T base a r n b p X Y d full
  by_cases m : a.atCond ()
  · obtain ⟨U,rfl⟩ := Spec.read_tree (n _ m)
    exact Or.inr ⟨m,U,rfl,Spec.local_step (current_sparse m b) base
      (fun D k => current_sparse m (p D k)),d.quotient full m U,(d.quotient full m U).exact⟩
  exact Or.inl ⟨m,d.trivial_order m r⟩

end OmegaAD.CS
