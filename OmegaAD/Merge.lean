import OmegaAD.Cones
import Mathlib.Data.Finset.Sort

noncomputable section
namespace OmegaAD.Tree
open Continuum Value Pattern Logic
variable {T : I → Ground} {n : ℕ}

namespace Bundle
variable (D : Fin n → Roots T) [NeZero n]
def merged : Roots T where
  X := X D
  small := inferInstance
  live := ⟨⟨0,Classical.arbitrary (D 0).X⟩⟩
  tree := index D
  height := (merge D).choose
  root := (merge D).choose_spec.choose
  legal z := ((T _).typed ((merge D).choose_spec.choose_spec.2 z.1 z.2)).2.2
  distinct := fun _ _ h => (merge D).choose_spec.choose_spec.1 (Prod.mk.inj h).2

theorem support_eq : (merged D).support = support D := by
  ext a
  rw [Roots.mem,support,Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨j,x⟩,h⟩
    exact ⟨j,Finset.mem_univ _,((D j).mem _).mpr ⟨x,h⟩⟩
  · rintro ⟨j,_,h⟩
    obtain ⟨x,l⟩ := ((D j).mem _).mp h
    exact ⟨⟨j,x⟩,l⟩

theorem part_nodes {a : I} {x : (merged D).Tuple} (h : (merged D).nodes a x) (j : Fin n) :
    (D j).nodes a (part D x j) :=
  fun k => (T ((D j).tree k)).trans ((merge D).choose_spec.choose_spec.2 j k) (h ⟨j,k⟩)

theorem edge_iff {a b : I} {x y : (merged D).Tuple} :
    (merged D).edge a x b y ↔ ∀ j, (D j).edge a (part D x j) b (part D y j) :=
  ⟨fun h j k => h ⟨j,k⟩,fun h z => h z.1 z.2⟩

end Bundle

variable {e : Table} {f : Paint}

theorem select_bad {s : S} (n : s.Nonempty) (h : ¬source e s) :
    ∃ t : S, t ⊆ s ∧ 1 ≤ t.card ∧ t.card ≤ 5 ∧ ¬source e t := by
  by_cases b : s.card ≤ 5
  · exact ⟨s,Finset.Subset.refl _,Finset.card_pos.mpr n,b,h⟩
  obtain ⟨t,sub,eq⟩ := Finset.exists_subset_card_eq (le_of_not_ge b)
  have r : Rule (source e) := rule_ground _ _ _
  exact ⟨t,sub,by omega,eq.le,fun g => (by decide : ¬(5 ≤ 4)) (eq ▸ r.bound _ g)⟩

theorem painted (h : Paints e T f) (D : Roots T) (bad : ¬source e D.support) :
    ∃ g : I → D.Tuple → ℕ, ∀ a x b y, D.edge a x b y → g a x ≠ g b y := by
  obtain ⟨s,sub,pos,sm,l⟩ := select_bad D.nonempty bad
  let v := s.orderEmbOfFin rfl
  have u : supp v = s := by
    ext a
    rw [mem_supp]
    change a ∈ Set.range v ↔ a ∈ s
    rw [show Set.range v = (s : Set I) from s.range_orderEmbOfFin rfl]
    rfl
  choose j hj using fun k => (D.mem (v k)).mp (sub (s.orderEmbOfFin_mem rfl k))
  refine ⟨fun a x => f _ v a (x ∘ j),?_⟩
  intro a x b y ed
  apply h _ pos sm v v.strictMono (u.symm ▸ l)
  intro k
  have m := ed (j k)
  rw [hj] at m
  exact m

end OmegaAD.Tree
