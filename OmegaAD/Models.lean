import OmegaAD.Meet

/-! Countable traces of the models in the properness criteria.
Ordinary dense sets need not be open. -/
noncomputable section
namespace OmegaAD.Spec
open Continuum Cardinal OmegaAD.Selection OmegaAD.Tree Set
variable {T : Ground} {X : Type}

theorem trivial_aux (h : Sparse (T.name Unit)) : Aux T Unit := by
  refine ⟨fun _ => ⟨nat 0,inc (nat 0),(inc_higher _).ne,(),le_rfl,le_rfl⟩,?_,h⟩
  intro X _ D g _ r
  refine ⟨r,le_rfl,fun x => ?_⟩
  obtain ⟨s,_,u⟩ := g x r
  rwa [Subsingleton.elim s r] at u

def DenseIn (D : Set (Cond T)) := ∀ p, ∃ q ≤ p, q ∈ D
def task {D : Set (Cond T)} (d : DenseIn D) : Request T Unit where
  hit q _ := q ∈ D
  dense p r := by
    obtain ⟨q,e,g⟩ := d p
    exact ⟨q,e,r,le_rfl,g⟩
  side _ h := h

def tall (T : Ground) (a : I) := {p : Cond T | a ≤ p.ht}
def compares (p : Cond T) := {q | q ≤ p ∨ ¬Compatible q p}

theorem dense_tall (T : Ground) (a : I) : DenseIn (tall T a) := by
  intro p
  obtain ⟨q,e,z,_⟩ := raise p (le_max_left p.ht a)
  exact ⟨q,e,(le_max_right ..).trans_eq z.symm⟩

theorem dense_cmp (p : Cond T) : DenseIn (compares p) := by
  intro q
  by_cases h : Compatible q p
  · obtain ⟨t,e,k⟩ := h
    exact ⟨t,e,Or.inl k⟩
  exact ⟨q,le_rfl,Or.inr h⟩

structure Model (T : Ground) extends Core T where
  sets : Set (Set (Cond T))
  few : sets.Countable
  reflect : ∀ D ∈ sets, ∃ d : DenseIn D, toCore.Reads (task d) ordinary
  height : ∀ a < cut, tall T a ∈ sets
  decide : ∀ p ∈ pts, compares p ∈ sets

namespace Model
variable (M : Model T)

def Master (q : Cond T) := ∀ D ∈ M.sets, ∃ p ∈ M.pts, p ∈ D ∧ q ≤ p

theorem master_mono {p q : Cond T} (m : M.Master p) (e : q ≤ p) : M.Master q := by
  intro D h
  obtain ⟨s,f,g,l⟩ := m D h
  exact ⟨s,f,g,e.trans l⟩

theorem predense {q : Cond T} (m : M.Master q) {D} (h : D ∈ M.sets)
    {p : Cond T} (l : p ≤ q) : ∃ s ∈ M.pts ∩ D, Compatible p s := by
  obtain ⟨s,f,g,e⟩ := m D h
  exact ⟨s,⟨f,g⟩,p,le_rfl,l.trans e⟩

def Works (B : Bundle T M.cut X) (D : Set (Cond T)) :=
  ∀ p ∈ M.pts, ∀ s, Legal (B.cost p) s →
    ∃ q ∈ M.pts, q ≤ p ∧ q ∈ D ∧ Room (B.cost q) s

theorem works [Nonempty X] (B : Bundle T M.cut X) {D} (h : D ∈ M.sets) : M.Works B D := by
  obtain ⟨_,u⟩ := M.reflect D h
  exact fun _ m _ k => M.meeting B u m k (r := ()) trivial

def library := ⋃ p ∈ M.pts, p.book

theorem small_library : M.library.Countable := M.small.biUnion fun p _ => p.count

end Model
end OmegaAD.Spec
