import Continuum.RaisedBranches

/-! # Computing the three predicates and branch formula at an adjusted height -/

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

def treeTrace {h : base i ≤ base m} {T : Γ → Tower.Tree i}
    (t : Trees.Named h C T) (v : C.Slot → Obj P) :=
  predicates (linkValue i (v t.height.slot)) (linkValue i (v t.pred.slot))

theorem tree_value (h : base i ≤ base m) (c : C.Ref (fun _ => Codec.carrier h))
    (A : C.Ref a) (B : C.Ref b) (hc : v c.slot = ground P (Batch.height i).ord) :
    truth (Trees.check h c A B).formula v =
      treeCheck (linkValue i (v A.slot)) (linkValue i (v B.slot)) := by
  simp (disch := simp only [Language.Matrix.add_some,hc]) only [Trees.check,
    Context.Bounded.congr,Context.Domain.all,Context.Domain.ex,Context.Domain.up,Codec.domain,
    Context.Ref.up,Context.Bounded.imp,Context.Bounded.and,Context.Bounded.or,Context.Ref.link,
    Context.Ref.inside,Context.Ref.eq,Context.last,at_all (Batch.height i).ord,at_ex (Batch.height i).ord,
    truth_imp,t_and,truth_or,t_eq,t_mem,truth_link,Language.Matrix.add_some,
    Language.Matrix.add_none,Compiled.slot_mem,Compiled.slot_eq]
  rfl

omit [Nonempty P] in
theorem start_value (y : NodeAt i) :
    (⨆ j : NodeAt i, Value.const P (j < y))ᶜ = Value.const P (Continuum.Index.rank y = 0) := by
  apply Value.ext
  intro p
  change _ ↔ Continuum.Index.rank y = 0
  rw [← Trees.zero_iff]
  constructor
  · rintro h ⟨j,k⟩
    exact h p le_rfl (pick_at j k)
  · intro h q _ a
    obtain ⟨_,_,j,t⟩ := (some_at ..).mp a q le_rfl
    exact h ⟨j,t⟩

variable {h : base i ≤ base m} {T : Γ → Tower.Tree i}

theorem bit_value (t : Trees.Named h C T) (c : C.Ref (fun _ => Codec.carrier h))
    (k : Fin 3) (x y : Γ → Points i) (X : C.Ref (fun γ => (Codec.ordinal h).val (x γ)))
    (Y : C.Ref (fun γ => (Codec.ordinal h).val (y γ)))
    (hc : v c.slot = ground P (Batch.height i).ord) {u w : NodeAt i}
    (hx : v X.slot = pointAt P u) (hy : v Y.slot = pointAt P w) :
    truth (t.bit c k x y X Y).formula v = treeTrace t v k u w := by
  fin_cases k
  · change truth ((Language.Matrix.ex c.slot (.link (some t.height.slot) (some X.slot) none)).and
      (Language.Matrix.ex c.slot (.mem none (some Y.slot))).neg) v = _
    simp only [t_and,t_neg,at_ex (Batch.height i).ord v c.slot _ hc,truth_link,t_mem,
      Language.Matrix.add_none,Language.Matrix.add_some,hx,hy,pointAt,Compiled.slot_mem]
    rw [start_value]
    rfl
  · change truth (Language.Matrix.link t.pred.slot X.slot Y.slot) v = _
    rw [truth_link,hx,hy]
    rfl
  · change truth (Language.Matrix.link t.height.slot X.slot Y.slot) v = _
    rw [truth_link,hx,hy]
    rfl

def branchTest (m : ℕ) (L R : NodeAt i → NodeAt i → Value P) :=
  ⨆ s : Candidates (width m) P, meetsTree L R ((Coordinates.ord P (Batch.height i).ord).trace s.val)

theorem branch_value (t : Trees.Named h C T) (c : C.Ref (fun _ => Codec.carrier h))
    (hc : v c.slot = ground P (Batch.height i).ord) :
    cert (width m) v (t.branch c).formula =
      branchTest m (linkValue i (v t.height.slot)) (linkValue i (v t.pred.slot)) := by
  simp only [Trees.Named.branch,Context.Code.congr,Context.any,Context.Bounded.code,
    cert_ex _ (infinite m),cert_fromBounded _ (infinite m),branchTest]
  apply iSup_congr
  intro S
  simp (disch := simp only [Language.Matrix.add_some,hc]) only [Context.Bounded.congr,
    Context.Domain.all,Context.Domain.ex,Context.Domain.up,Codec.domain,Context.Ref.up,
    Context.Bounded.imp,Context.Bounded.and,Context.Bounded.up,truth_rename,
    Trees.Named.level,Trees.Named.before,Trees.Named.up,Context.Ref.link,Context.Ref.inside,
    Context.last,at_all (Batch.height i).ord,at_ex (Batch.height i).ord,truth_imp,t_and,t_mem,
    truth_link,Language.Matrix.add_some,Language.Matrix.add_none,Function.comp_apply,Compiled.slot_mem]
  rfl
end Continuum.FiniteHeight.Raised
end
