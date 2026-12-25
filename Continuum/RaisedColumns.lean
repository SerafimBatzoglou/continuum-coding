import Continuum.RaisedMatrices

/-! # An internal isomorphism certificate computes the order type of the named image -/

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

open Set StationaryName
open Iteration.Final (Same reads reads_iff)
open Values (Separated edges Presents RealizesRelation)
variable {κ μ : Cardinal.{0}} {I J : Type} {x y z f : Obj P}

open Batch (BijAt)
open SmallName.Compiled (graph bijective compare_images Maps agree_at)
variable {A : Listing P I} {B : Listing P J} {g : I → Obj P}

theorem image_congr {x y x' y' : Obj P} (a : (x =ᴮ x').atCond p) (b : (y =ᴮ y').atCond p)
    (h : (imageLt z f x y).atCond p) : (imageLt z f x' y').atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨r,k,i,u,t⟩ := (some_at ..).mp h q l
  obtain ⟨s,d,j,w,e,g,v⟩ := (some_at ..).mp t r le_rfl
  have sp := d.trans (k.trans l)
  exact ⟨s,d.trans k,pick_at i ⟨Value.down _ d u,pick_at j ⟨w,
    mem_subst (pair_of_eq (Value.down _ sp a) (eq_refl _ _)) (eq_refl _ _) e,
    mem_subst (pair_of_eq (Value.down _ sp b) (eq_refl _ _)) (eq_refl _ _) g,v⟩⟩⟩

variable {u v : Continuum.Index κ} {w : Continuum.Index μ} {F G : Obj P}

theorem induced_iff (w : Continuum.Index μ) (F : Obj P) (u : Continuum.Index κ)
    (i j : Iio u) :
    (Batch.induced (matrix (whole P κ) (cut P w) F) u i j).atCond p ↔
      (imageLt (pointAt P w) F (pointAt P i.val) (pointAt P j.val)).atCond p := by
  constructor
  · intro h
    apply Value.regular
    intro q l
    obtain ⟨r,k,x,a⟩ := (some_at ..).mp h q l
    obtain ⟨s,d,y,⟨e,g⟩,lt⟩ := (some_at ..).mp a r le_rfl
    have b : (pointAt P x.val ∈ᴮ pointAt P y.val).atCond s := by
      rw [at_rank,at_rank]
      exact mem_lt (Continuum.Index.rank_lt_rank.mpr lt) s
    exact ⟨s,d.trans k,pick_at (pointAt P x.val) ⟨(cut P w).entry x s,
      pick_at (pointAt P y.val) ⟨(cut P w).entry y s,e,g,b⟩⟩⟩
  · intro h
    apply Value.regular
    intro q l
    obtain ⟨r,k,a,b,c⟩ := (some_at ..).mp h q l
    obtain ⟨s,d,t,g,e,f,lt⟩ := (some_at ..).mp c r le_rfl
    obtain ⟨o,h,x,ex⟩ := (cut P w).localize b s d
    obtain ⟨n,m,y,ey⟩ := (cut P w).localize g o h
    have ns := m.trans h
    have xy := mem_subst (Value.down _ m ex) ey (Value.down _ ns lt)
    change (pointAt P x.val ∈ᴮ pointAt P y.val).atCond n at xy
    rw [at_rank,at_rank] at xy
    exact ⟨n,ns.trans (d.trans k),pick_at x (pick_at y ⟨⟨mem_subst
      (pair_of_eq (eq_refl _ _) (Value.down _ m ex)) (eq_refl _ _) (Value.down _ ns e),
      mem_subst (pair_of_eq (eq_refl _ _) ey) (eq_refl _ _) (Value.down _ ns f)⟩,
      Continuum.Index.rank_lt_rank.mp (lt_of_mem xy)⟩)⟩

def columnProof (w : Continuum.Index μ) (F : Obj P) (u v : Continuum.Index κ) (G : Obj P) :=
  isoGraph (imageLt (pointAt P w) F) (pointAt P u) (pointAt P v) G

theorem column_sound (h : (columnProof w F u v G).atCond p) :
    Batch.HasType (matrix (whole P κ) (cut P w) F) u (Continuum.Index.rank v) p := by
  obtain ⟨g,sep,onG⟩ := on_graph (A := cut P u) (z := pointAt P v) (f := G) h.1
  have eq := onG.range
  rw [at_rank] at eq
  refine ⟨g,⟨sep,Values.transfer_transitive (ground_transitive _ _) eq,?_⟩,eq_flip eq⟩
  intro i j q l
  have a := (imp_at ..).mp ((all_at ..).mp h.2 (pointAt P i.val)) q l ((cut P u).entry i q)
  have b := (imp_at ..).mp ((all_at ..).mp a (pointAt P j.val)) q le_rfl ((cut P u).entry j q)
  exact (induced_iff w F u i j).trans (((agree_at ..).mp b q le_rfl).trans (onG.edge i j q l))

theorem column_complete (a : Fits m (cut P u)) (b : Fits m (cut P v))
    (h : Batch.HasType (matrix (whole P κ) (cut P w) F) u (Continuum.Index.rank v) p) :
    ∃ G : Candidates (width m) P, (columnProof w F u v G.val).atCond p := by
  obtain ⟨g,real,eq⟩ := h
  rw [← at_rank] at eq
  obtain ⟨G,onG⟩ := a.realize b eq
  refine ⟨G,onG.bijection real.inj,?_⟩
  simp only [all_at,imp,imp_at]
  intro x q l hx y r d hy
  apply Value.regular
  intro s k
  obtain ⟨t,j,i,ex⟩ := (cut P u).localize hx s (k.trans d)
  obtain ⟨o,c,z,ey⟩ := (cut P u).localize hy t (j.trans k)
  refine ⟨o,c.trans j,(agree_at ..).mpr ?_⟩
  intro n e
  have np := e.trans (c.trans (j.trans (k.trans (d.trans l))))
  have left := Value.down _ (e.trans c) ex
  have right := Value.down _ e ey
  have go := (induced_iff (p := n) w F u i z).symm.trans
    ((real.rel i z n np).trans (onG.edge i z n np).symm)
  exact ⟨fun H => image_congr (eq_flip left) (eq_flip right) (go.mp (image_congr left right H)),
    fun H => image_congr (eq_flip left) (eq_flip right) (go.mpr (image_congr left right H))⟩

end Continuum.FiniteHeight.Raised
end
