import SingularAdaptChecked
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt.Apply
open Continuum Cardinal Language
variable {α : Type} {W : Type 1}
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open SmallName Internal Value
open Check (big cells)
open Sentence (Input Quiz Out args call core task compile sigma Prepared read call_comp checked
  read_value unique hit full value subset_shift)
open FiniteHeight.Template.Boolean (truth_sub list_truth)
open SmallName.Compiled (t_mem t_eq t_and t_neg)
open Continuum.Index (rank rank_lt ofOrd rank_ofOrd)
open Iteration.Final (Same)
variable {P : Type} [Preorder P] [Nonempty P] {p r : P} {q : Quiz → Obj P}
  {A : Built top book P}

variable {b x y w : Obj P} {i : Token}
open StationaryName (Name)

theorem inspect (h : (x ⊆ᴮ ground P top.ord).atCond p)
    (t : ∀ i, ∀ r ≤ p, (cells x i).atCond r → (cells y i).atCond r)
    (w : Obj P) (l : r ≤ p) (a : (w ∈ᴮ x).atCond r) : (w ∈ᴮ y).atCond r := by
  rw [bSet.subset_unfold',all_at] at h
  have m := (imp_at ..).mp (h w) r l a
  apply Value.regular
  intro d j
  obtain ⟨s,k,u,g,e⟩ := (mem_ground ..).mp m d j
  let i : Continuum.Index top := ofOrd u g
  have b : (w =ᴮ ground P (rank i)).atCond s := by rw [show rank i = u from rank_ofOrd g]; exact e
  have z : (cells x i).atCond s := mem_subst b (eq_refl _ _) (Value.down _ (k.trans j) a)
  exact ⟨s,k,mem_subst (eq_flip b) (eq_refl _ _) (t i s (k.trans (j.trans l)) z)⟩

theorem by_cells (u : (x ⊆ᴮ ground P top.ord).atCond p) (v : (y ⊆ᴮ ground P top.ord).atCond p)
    (h : ∀ j, Same p (cells x j) (cells y j)) : (x =ᴮ y).atCond p :=
  (Internal.eq_iff ..).mpr fun w _ l =>
    ⟨inspect u (fun i r k => (h i r k).mp) w l,inspect v (fun i r k => (h i r k).mpr) w l⟩

theorem represent (f : Name top P) : ∃ x : Candidates top P, cells x.val = f ∧
    ∀ p, (x.val ⊆ᴮ ground P top.ord).atCond p := by
  let C : Coordinates P (Continuum.Index top) :=
    ⟨fun i => ground P (rank i),fun {_ _ _} e => Continuum.Index.rank_inj (point_value e)⟩
  have h : Check.modest C := ⟨(mk_ord_toType _).le,fun i =>
    Packed.ground_packed big _ (lt_ord.mp (rank_lt i)).le⟩
  refine ⟨⟨_,C.packed_write big h.1 h.2 f⟩,C.trace_write f,?_⟩
  intro p
  change (C.write f ⊆ᴮ _).atCond _
  rw [Coordinates.write,bSet.subset,all_at]
  intro i
  rw [imp,imp_at]
  exact fun r _ _ => mem_lt (rank_lt i) r

theorem findOrdinal (cap : Bounds top P) (h : Packed top b) (t : (ordinalValue b).atCond p) :
    ∃ r ≤ p, ∃ i : Token, (b =ᴮ ground P (rank i)).atCond r := by
  have g := cap.ordinal h t
  obtain ⟨q,l,a,c,e⟩ := (mem_ground ..).mp g p le_rfl
  exact ⟨q,l,ofOrd _ c,by rw [rank_ofOrd]; exact e⟩

end Singular.Signal.Adapt.Apply
end
