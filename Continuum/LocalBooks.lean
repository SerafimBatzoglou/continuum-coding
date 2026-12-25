import Continuum.FloorProgram

/-! # Compressing subset names to small lists on a dense presentation of the base -/

noncomputable section
namespace Continuum.Preparation.Batch.Schedule
open Cardinal Set Value BooleanTest StationaryName
open Iteration (Plan Code Raw Trees Rules Stage ListName prior prior_eq)
open Iteration.ListName (code_size before)
open Iteration.Final (Same)
open BooleanTest.Game (left_at right_at pick_at)
variable {P I : Type} [Preorder P] {κ μ τ ρ : Cardinal.{0}} {Y : Type}
  {S : Set P} {T : Trees P I}

abbrev Word (κ μ : Cardinal.{0}) (S : Set P) (I : Type) :=
  {w : Set (Index κ × Code S I) // #w ≤ μ}

omit [Preorder P] in
theorem count (inf : ℵ₁ ≤ τ) (l : κ ≤ τ) (pow : τ ^ μ = τ) (small : #S ≤ τ)
    (len : #I ≤ τ) : #(Word κ μ S I) ≤ τ :=
  bounded (aleph0_lt_aleph_one.le.trans inf) pow (Iteration.ListName.prod
    (aleph0_lt_aleph_one.le.trans inf) ((mk_ord_toType _).le.trans l) (code_size inf small len))

variable [LinearOrder I] {D : Plan T}

def read (w : Word κ μ S I) (R : Rules T) (A : Set I) : Name κ (Iteration.Stage R A) :=
  fun k => ⨆ p : {p : Iteration.Stage R A // ∃ h : p.val.base ∈ S,
      (k,⟨p.val.base,h⟩,p.val.code.2) ∈ w.val}, cone p.val

theorem cover (inf : ℵ₀ ≤ μ) (reg : RegularHeight ρ) (l : κ ≤ μ) (lt : μ < ρ)
    (dense : ∀ p, ∃ q ∈ S, q ≤ p) (block : I → Index ρ)
    (cap : CollectsAt μ D.Cond) (x : Name κ D.Cond) (p : D.Cond) :
    ∃ q ≤ p, ∃ w : Word κ μ S I, ∃ a : Index ρ, ∀ b ≥ a,
      ∀ (init : IsLowerSet (before block b)) k, Same q
        (pull (D.restrictTo init) (read w (prior D.terms (before block b)) (before block b) k))
        (x k) := by
  let U (k : Index κ) := {r : D.Cond | r.val.base ∈ S ∧ (x k).atCond r}
  obtain ⟨q,d,t,sub,sz,pred⟩ := cap.select inf ((mk_ord_toType _).le.trans l) U p
  let Z := Σ k, ↥(t k)
  let encode (z : Z) : Index κ × Code S I :=
    (z.1,⟨z.2.val.val.base,(sub _ z.2.property).1⟩,z.2.val.val.code.2)
  let w : Word κ μ S I := ⟨range encode,mk_range_le.trans sz⟩
  let s := ⋃ u : Z, u.2.val.val.supp
  have hs : #s ≤ μ := Delta.union_bound inf sz fun u =>
    (lt_aleph0_iff_set_finite.mpr u.2.val.val.fin).le.trans inf
  obtain ⟨a,bound⟩ := reg.strict_bound (hs.trans_lt lt) (fun i => block i.val)
  refine ⟨q,d,w,a,?_⟩
  intro b ba init k
  rw [read,pull_join]
  simp_rw [D.prefix_cone init]
  intro r e
  constructor
  · intro m
    apply Value.regular
    intro y f
    obtain ⟨v,g,⟨z,h,⟨⟨j,t⟩,eq⟩⟩,o⟩ := (some_at ..).mp m y f
    have j_eq : j = k := congrArg Prod.fst eq
    subst j
    obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj (congrArg Prod.snd eq)
    have below : z.val ≤ t.val.val :=
      Raw.equiv (Prod.ext (congrArg Subtype.val eq₁.symm) eq₂.symm)
    obtain ⟨u,a,c⟩ := o v le_rfl
    exact ⟨u,a.trans g,Value.down _ (show u ≤ t.val from le_trans c below) (sub _ t.property).2⟩
  intro m
  apply (some_at ..).mpr
  intro y f
  obtain ⟨u,h,v⟩ := dense y.val.base
  have g := Raw.strengthen (a := y.val) v
  let z : D.Cond := ⟨_,y.property.shrink g Subset.rfl⟩
  have zy : z ≤ y := g
  obtain ⟨r,hr,v,vz,vr⟩ := pred k z (zy.trans (f.trans e))
    ⟨h,Value.down _ (zy.trans f) m⟩
  have dom : r.val.supp ⊆ before block b := by
    intro i hi
    exact (bound ⟨i,mem_iUnion.mpr ⟨⟨k,r,hr⟩,hi⟩⟩).trans_le ba
  let u : D.Prefix (before block b) :=
    ⟨r.val,r.property.change (fun _ hi => (prior_eq _ (dom hi)).symm),dom⟩
  exact ⟨v,vz.trans zy,⟨u,(sub _ hr).1,⟨⟨k,r,hr⟩,rfl⟩⟩,fun a av => ⟨a,le_rfl,av.trans vr⟩⟩

end Continuum.Preparation.Batch.Schedule
end
