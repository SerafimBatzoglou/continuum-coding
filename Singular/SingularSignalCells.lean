import SingularSignalChecked
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Sentence
open Continuum Cardinal Language
variable {α : Type} {W : Type 1}
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open SmallName Internal Value
open Diagram (Token limit book)
open Stage (Listed see)
open Literal (big enough cells levels)
open FiniteHeight.Template.Boolean (truth_sub list_truth)
open SmallName.Compiled (t_mem t_eq t_and t_neg)
open Ladder (lvl)
open Continuum.Index (rank rank_lt ofOrd rank_ofOrd)
open Iteration.Final (Same)
variable {P : Type} [Preorder P] [Nonempty P] {p r : P} {q : Quiz → Obj P}
  {ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁} {A : Listed K limit (book ch) P}

variable {b x y w : Obj P} {i : Token}
open StationaryName (Name)

theorem subset_shift (e : (y =ᴮ w).atCond p) (h : (x ⊆ᴮ y).atCond p) :
    (x ⊆ᴮ w).atCond p := by
  rw [bSet.subset_unfold',all_at] at h ⊢
  exact fun i => (imp_at ..).mpr fun r l t =>
    mem_subst (eq_refl _ _) (Value.down _ l e) ((imp_at ..).mp (h i) r l t)

theorem inspect (h : (x ⊆ᴮ ground P K.ord).atCond p)
    (t : ∀ i, ∀ r ≤ p, (cells x i).atCond r → (cells y i).atCond r)
    (w : Obj P) (l : r ≤ p) (a : (w ∈ᴮ x).atCond r) : (w ∈ᴮ y).atCond r := by
  rw [bSet.subset_unfold',all_at] at h
  have m := (imp_at ..).mp (h w) r l a
  apply Value.regular
  intro d j
  obtain ⟨s,k,u,g,e⟩ := (mem_ground ..).mp m d j
  let i : Continuum.Index K := ofOrd u g
  have b : (w =ᴮ ground P (rank i)).atCond s := by rw [show rank i = u from rank_ofOrd g]; exact e
  have z : (cells x i).atCond s := mem_subst b (eq_refl _ _) (Value.down _ (k.trans j) a)
  exact ⟨s,k,mem_subst (eq_flip b) (eq_refl _ _) (t i s (k.trans (j.trans l)) z)⟩

theorem by_cells (u : (x ⊆ᴮ ground P K.ord).atCond p) (v : (y ⊆ᴮ ground P K.ord).atCond p)
    (h : ∀ j, Same p (cells x j) (cells y j)) : (x =ᴮ y).atCond p :=
  (Internal.eq_iff ..).mpr fun w _ l =>
    ⟨inspect u (fun i r k => (h i r k).mp) w l,inspect v (fun i r k => (h i r k).mpr) w l⟩

theorem represent (f : Name K P) : ∃ x : Candidates K P, cells x.val = f ∧
    ∀ p, (x.val ⊆ᴮ ground P K.ord).atCond p := by
  let C : Coordinates P (Continuum.Index K) :=
    ⟨fun i => ground P (rank i),fun {_ _ _} e => Continuum.Index.rank_inj (point_value e)⟩
  have h : Literal.modest C := ⟨(mk_ord_toType _).le,fun i =>
    Packed.ground_packed big _ (lt_ord.mp (rank_lt i)).le⟩
  refine ⟨⟨_,C.packed_write big h.1 h.2 f⟩,C.trace_write f,?_⟩
  intro p
  change (C.write f ⊆ᴮ _).atCond _
  rw [Coordinates.write,bSet.subset,all_at]
  intro i
  rw [imp,imp_at]
  exact fun r _ _ => mem_lt (rank_lt i) r

theorem findOrdinal (cap : Collects K P) (h : Packed K b) (t : (ordinalValue b).atCond p) :
    ∃ r ≤ p, ∃ i : Token, (b =ᴮ ground P (rank i)).atCond r := by
  have g := small_ord big cap _ ((Internal.ordinal_iff ..).mp t) (h.in_domain big cap le_rfl p)
  obtain ⟨q,l,a,c,e⟩ := (mem_ground ..).mp g p le_rfl
  exact ⟨q,l,ofOrd _ c,by rw [rank_ofOrd]; exact e⟩

end Singular.Signal.Sentence
end
