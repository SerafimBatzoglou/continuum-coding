import Continuum.RaisedNames

/-! # Uniqueness and the two stationarity implications on arbitrary input names -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)
open Preparation
open Preparation.Batch (width infinite height_le)
open Values (pointAt at_rank Reads reads_lex)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
open Iteration.Final BooleanTest
variable {i n : ℕ} {ρ : Cardinal.{0}}


open Set StationaryName
open Values (at_all at_ex guard_sup guard_inf)
variable {κ μ : Cardinal.{0}}

open Batch.Grove (Bits Proper Branch)
open Tower Tower.Syntax

open Template Template.Boolean

variable {F : Language.Matrix (Params (n+1))}
    {B : NodeAt (n+2) → Name (Batch.height (n+1)) P}
    {i x y d e w u c : Entry (n+1) P}

def rowValue (F : Language.Matrix (Params m)) (i x d w : Obj P) :=
  ordinalValue i ⊓ (x ⊆ᴮ topSet P m ⊓ ((d =ᴮ z P ⊔ singletonValue d) ⊓
    truth F (Template.args (levels P m) i x d w)))

theorem graph_truth (F : Language.Matrix (Params m)) (v : α → Obj P)
    (a : Fin (m+1) → α) (i x d w : α) (h : v ∘ a = levels P m) :
    truth (Template.graph F a i x d w) v = rowValue F (v i) (v x) (v d) (v w) := by
  have e : v ∘ Template.args a i x d w =
      Template.args (levels P m) (v i) (v x) (v d) (v w) := by
    funext j
    rcases j with j|(_|_|_|_)
    · exact congrFun h j
    all_goals rfl
  have t : v (a (Fin.last m)) = topSet P m := congrFun h (Fin.last m)
  simp only [Template.graph,Compiled.t_and,truth_ordinal,truth_sub,truth_or,empty_truth,
    unit_truth,truth_rename,e,t,rowValue]

variable {j : NodeAt (n+2)} {Y : NodeAt (n+1) → Value P} {b : Value P}

theorem canonical (s : Interprets F B)
    (h : (rowValue F i.val x.val d.val w.val).atCond p)
    (ei : (i.val =ᴮ (atOrd P _ j).val).atCond p)
    (ex : (x.val =ᴮ (write Y).val).atCond p)
    (ed : (d.val =ᴮ (flag (n+1) b).val).atCond p) :
    (∀ k, Same p (Y k) (B j k)) ∧ Same p b (internalTag Y) := by
  have a : ∀ k, Same p (row Y b k) (row (B j) (internalTag (B j)) k) := by
    apply (s.matrix j Y b p).mp
    apply pick_at w
    apply truth_subst F h.2.2.2
    rintro (_|(_|_|_|_))
    · exact eq_refl _ _
    · exact ei
    · exact ex
    · exact ed
    · exact eq_refl _ _

  have f : ∀ k, Same p (Y k) (B j k) := fun k => a (some k)
  exact ⟨f,fun q l => (a none q l).trans (tag_congr f q l).symm⟩

theorem from_canonical (h : (atRow F j Y b w).atCond p)
    (ei : (i.val =ᴮ (atOrd P _ j).val).atCond p)
    (ex : (x.val =ᴮ (write Y).val).atCond p) :
    (rowValue F i.val x.val (flag (n+1) b).val w.val).atCond p := by
  refine ⟨(Internal.ordinal_iff ..).mpr (ord_eq_subst (eq_flip ei) (ground_ord _ _)),?_,?_,?_⟩
  · have a := write_sub Y p
    rw [subset_unfold',all_at] at a ⊢
    intro t
    apply (imp_at ..).mpr
    exact fun q l m => (imp_at ..).mp (a t) q l (mem_subst (eq_refl _ _) (Value.down _ l ex) m)
  · rw [flag,bit_empty,bit_unit,sup_comm,sup_compl_eq_top]
    trivial
  · apply truth_subst F h
    rintro (_|(_|_|_|_))
    · exact eq_refl _ _
    · exact eq_flip ei
    · exact eq_flip ex
    · exact eq_refl _ _
    · exact eq_refl _ _

def subsetRead (x : Entry m P) := (points P m).trace x.val

theorem unique (s : Interprets F B)
    (g : (rowValue F i.val x.val d.val w.val).atCond p)
    (k : (rowValue F i.val y.val e.val u.val).atCond p) :
    (x.val =ᴮ y.val ⊓ d.val =ᴮ e.val).atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨r,a,j,b⟩ := local_ord s.basis i g.1 q l
  have rp := a.trans l
  have X := local_set (Value.down _ rp g.2.1)
  have Y := local_set (Value.down _ rp k.2.1)
  have D := local_bit (m := 0) (Value.down _ rp g.2.2.1)
  have E := local_bit (m := 0) (Value.down _ rp k.2.2.1)
  have G := canonical (i := i) (x := x) (d := d) (w := w) s (Value.down _ rp g) b X D
  have K := canonical (i := i) (x := y) (d := e) (w := u) s (Value.down _ rp k) b Y E
  have eq : ∀ k, Same r ((points P (n+1)).trace x.val k) ((points P (n+1)).trace y.val k) :=
    fun t v l => (G.1 t v l).trans (K.1 t v l).symm
  have ee : Same r (z P ∈ᴮ d.val) (z P ∈ᴮ e.val) :=
    fun t v => (G.2 t v).trans ((tag_congr eq t v).trans (K.2 t v).symm)
  exact ⟨r,a,eq_trans (eq_trans X (set_ext eq)) (eq_flip Y),
    eq_trans (eq_trans D (bit_ext ee)) (eq_flip E)⟩

theorem positive (s : Interprets F B)
    (g : (rowValue F i.val x.val d.val w.val).atCond p)
    (hd : (singletonValue d.val).atCond p)
    (hc : (clubValue (n+1) c.val).atCond p) :
    (hitValue x.val c.val).atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨r,a,j,b⟩ := local_ord s.basis i g.1 q l
  have rp := a.trans l
  have X := local_set (Value.down _ rp g.2.1)
  have D := local_bit (m := 0) g.2.2.1
  have h : (z P ∈ᴮ d.val).atCond p := by
    have W := unit_truth (fun _ : Unit => d.val) ()
    have V := unit_truth (fun _ : Unit => (Template.Boolean.bit (m := 0) (z P ∈ᴮ d.val)).val) ()
    rw [bit_unit] at V
    rw [← V]
    exact truth_subst _ (v := fun _ => d.val) (W.symm ▸ hd) (fun _ => D)
  have eq := eq_trans D (bit_ext (e := ⊤) (fun t u => iff_of_true (Value.down _ u h) trivial))
  have G := canonical (i := i) (x := x) (d := d) (w := w) s
    (Value.down _ rp g) b X (Value.down _ rp eq)
  exact ⟨r,a,meets_of_stationary X ((G.2 r le_rfl).mp trivial) (Value.down _ rp hc)⟩

theorem negative (s : Interprets F B)
    (g : (rowValue F i.val x.val d.val w.val).atCond p)
    (hd : (d.val =ᴮ z P).atCond p) :
    dense p fun q => ∃ a : Entry (n+1) P,
      (clubValue (n+1) a.val ⊓ (hitValue x.val a.val)ᶜ).atCond q := by
  intro q l
  obtain ⟨r,a,j,b⟩ := local_ord s.basis i g.1 q l
  have rp := a.trans l
  have X := local_set (Value.down _ rp g.2.1)
  have D : ((Template.Boolean.bit (m := 0) (⊥ : Value P)).val =ᴮ z P).atCond p := by
    rw [bit_empty,compl_bot]
    trivial
  have G := canonical (i := i) (x := x) (d := d) (w := w) s
    (Value.down _ rp g) b X (Value.down _ rp (eq_trans hd (eq_flip D)))
  obtain ⟨t,k,C,hC,miss⟩ := StationaryName.miss_club (fun c => (G.2 r le_rfl).mpr c)
  refine ⟨t,k.trans a,write C,(write_club _).mpr hC,?_⟩
  intro u e m
  have hit := (hit_iff (Value.down _ (e.trans k) X)).mp m
  rw [write,Coordinates.trace_write] at hit
  exact miss u e hit


theorem total_rows (s : Interprets F B) (hi : (ordinalValue i.val).atCond p) :
    dense p fun q => ∃ x d w : Entry (n+1) P,
      (rowValue F i.val x.val d.val w.val).atCond q := by
  intro q l
  obtain ⟨r,a,j,b⟩ := local_ord s.basis i hi q l
  have g := (s.matrix j (B j) (internalTag (B j)) r).mpr fun _ _ _ => Iff.rfl
  obtain ⟨t,k,w,h⟩ := (some_at ..).mp g r le_rfl
  exact ⟨t,k.trans a,write (B j),flag _ (internalTag (B j)),w,from_canonical (i := i)
    (x := write (B j)) h (Value.down _ k b) (eq_refl _ _)⟩

theorem onto_rows (s : Interprets F B) (hx : (x.val ⊆ᴮ topSet P (n+1)).atCond p) :
    dense p fun q => ∃ i d w : Entry (n+1) P,
      (rowValue F i.val x.val d.val w.val).atCond q := by
  intro q l
  obtain ⟨r,a,j,b⟩ := s.onto (subsetRead x) q
  have g := (s.matrix j (subsetRead x) (internalTag (B j)) r).mpr (by
    rintro (_|k) u d
    · rfl
    · exact (b k u d).symm)
  obtain ⟨t,k,w,h⟩ := (some_at ..).mp g r le_rfl
  exact ⟨t,k.trans a,atOrd P _ j,flag _ (internalTag (B j)),w,from_canonical
    (i := atOrd P _ j) (x := x) h (eq_refl _ _)
    (local_set (Value.down _ (k.trans (a.trans l)) hx))⟩

end Continuum.FiniteHeight.Raised
end
