import SingularAdaptSingle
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

open SingularProduct
open Wide.First (bandCof bandSing)
open Preparation.Batch (Separated)

omit [Nonempty P] in
theorem kept (b : Bounds top P) : Preparation.Preserved P top := by
  intro α lt p f total single onto
  have fn : Preparation.Batch.FunctionAt f p := ⟨total,single⟩
  obtain ⟨n,g⟩ := cofinal (lt_ord.mp lt)
  let ρ := level (n+1)
  have cap : #(Continuum.Index ρ) ≤ #(Continuum.Index top) := by
    rw [mk_ord_toType,mk_ord_toType]
    exact (short _).le
  obtain ⟨e⟩ := (le_def _ _).mp cap
  let _ := Continuum.Index.nonempty (fits (n+1))
  let a := Function.invFun e
  have j := push_fn fn a
  apply b.preserve n α (lt_ord.mpr (g.trans (up _))) p _ j.total j.single
  intro x
  obtain ⟨y,eq⟩ := Function.invFun_surjective e.injective x
  apply (some_at ..).mpr
  intro q k
  obtain ⟨r,d,i,m⟩ := (some_at ..).mp (onto y) q k
  exact ⟨r,d,i,by rw [← eq]; exact push_le f a i y r m⟩

theorem newReals (A : Built top book P) (Y : Candidates top P) :
    ∃ x : Candidates top P, ∀ p,
      (x.val ⊆ᴮ ground P Ordinal.omega0).atCond p ∧ ((x.val ∈ᴮ Y.val)ᶜ).atCond p := by
  obtain ⟨f,d⟩ := Stage.separated A.reals
  let g := Packing.lift (Order.le_succ top)
  let C := fun i => f (g i)
  have e : Separated C := by
    intro x y p h
    by_contra ne
    obtain ⟨r,l,n,a,b⟩ := d (g x) (g y) (g.injective.ne ne) p
    exact b r le_rfl ((h n r l).mp a)
  obtain ⟨S,_⟩ := Moving.late (bandSing δ) (bandCof δ) room
  exact Wide.Fresh.missing S e (kept A.bounds) Y

end Singular.Signal.Adapt.Apply
end
