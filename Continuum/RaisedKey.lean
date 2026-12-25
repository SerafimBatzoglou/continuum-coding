import Continuum.RaisedBinders

/-! # The syntactic key selector recovers exactly the prepared first table -/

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
open Tower Tower.Syntax Iteration.Final BooleanTest
variable {i n : ℕ} {ρ : Cardinal.{0}}

open Language.Assembly

theorem number_value (h : i ≤ m+1) (inf : ℵ₀ ≤ ρ) (v : C.Slot → Obj P) (n : ℕ) (p : P) :
    Computes (number (C := C) h n) v (pointAt P (Packing.nat inf n)) p := by
  rw [at_rank]
  simp only [Packing.nat,Function.Embedding.coeFn_mk,Continuum.Index.rank_ofOrd]
  exact (numeral_value v n p).congr _

theorem tag_value (h : 1 ≤ m) {x : Γ → Points 1}
    {u : C.Term (fun γ => coord h (x γ))} {j : Points 1}
    (a : Computes u v (pointAt P j) p) (b : Bool) :
    Computes (tagCode h x u b) v (pointAt P (Tower.tag (j,b))) p := by
  let l := h.trans (Nat.le_succ _)
  have small : base 1 ≤ Order.succ (width m) :=
    Batch.Grove.one_eq.ge.trans ((height_le 1).trans
      ((Batch.increasing.monotone h).trans (Order.le_succ _)))
  have t := single (C := C) (g := fun _ => Packing.bit (Tower.inf 1) b)
    (mono l) (Tower.inf 1) small (Tower.inf 1) (number_value (C := C) l (Tower.inf 1) v b.toNat p)
  exact (t.cons (g := x) a).rank

theorem test_value {T : Batch.Rows n P} (key : Batch.Arrays.LiteralValues T)
    (e : m = n+1) (h : 2 ≤ m) {c : Cards C} (s : Levels c v)
    {j : Γ → Points 1} {t : C.Term (fun γ => coord (show 1 ≤ m by omega) (j γ))}
    (k : Continuum.Index (Batch.height 1)) (b : Bool) (u : ∀ p, Computes t v (pointAt P (Tower.tag (Batch.Arrays.index k,b))) p) :
    cert (width m) v (Tower.Syntax.test h c j t).formula =
      lit (T.key k) b := by
  let a := fun γ => coord (show 1 ≤ m by omega) (j γ)
  let f := bitArgs ((c 1 (by omega)).keep a).slot ((c 2 h).keep a).slot (C.known a).slot
  have he : add v (pointAt P (Tower.tag (Batch.Arrays.index k,b))) ∘ f = Adjusted.Compiled.args P (Batch.Arrays.tag k b) := by
    funext i
    cases i with
    | m =>
      exact (s 1 (by omega)).trans
        (congrArg (fun ρ : Cardinal.{0} => ground P ρ.ord) (Batch.Grove.one_eq.trans first_eq))
    | k => exact s 2 h
    | index => exact Values.index_arg _
  apply Value.ext
  intro p
  simp only [Tower.Syntax.test]
  rw [(u p).use]
  change (cert _ _ (TestFormula.uniform.rename f)).atCond _ ↔ _
  rw [cert_rename,he,e,key.inner]

theorem select_iff {T : Batch.Rows n P} (key : Batch.Arrays.LiteralValues T)
    (e : m = n+1) (cap : CollectsAt (width m) P) (h : 2 ≤ m) {c : Cards C} (s : Levels c v)
    (A : C.Ref a) (p : P) :
    (cert (width m) v (Tower.Syntax.select h c A).formula).atCond p ↔
      ∀ k, Same p (pointAt P k ∈ᴮ v A.slot) (T.key k) := by
  let l : 1 ≤ m := by omega
  let r := (Codec.ordinal (mono l)).val
  unfold Tower.Syntax.select
  rw [each cap _ _ ((height_le 1).trans (Batch.increasing.monotone l)) (s 1 l),all_at]
  apply forall_congr'
  intro k
  erw [by_bit (C := C.bind r) (v := add v (pointAt P k))]
  rw [← reads_iff]
  apply iff_of_eq
  apply congrArg (fun u : Value P => u.atCond p)
  apply congrArg (reads (pointAt P k ∈ᴮ v A.slot))
  funext b
  apply test_value key e h (s.up r (pointAt P k)) (j := fun z => Tower.tag (z.2,b)) k b
  intro q
  apply tag_value (x := Prod.snd) l
  change Computes (C.last r).term _ (pointAt P (Packing.lift Batch.Grove.one_eq.le k)) _
  rw [Values.point_lift]
  exact at_point (v := add v (pointAt P k)) l Prod.snd (C.last r) rfl q

end Continuum.FiniteHeight.Raised
end
