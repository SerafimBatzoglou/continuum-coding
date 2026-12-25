import Continuum.RaisedTableRead

/-! # Quantification over all partial tables at an adjusted height -/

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


open Set StationaryName
open Values (at_all at_ex guard_sup guard_inf)
variable {κ μ : Cardinal.{0}}

open Batch (Board Address readValue)
variable {Z : Board (Batch.height i) P} {d : Bool} {b' : Address (Batch.height i) (Batch.height (i+1))}

theorem relation_surjective (h : i ≤ m) (r : NodeAt i → NodeAt i → Value P) :
    ∃ z : Candidates (width m) P, linkValue i z.val = r :=
  (fits_whole h).write (fits_whole h) r

def table (Z : Board κ P) : Value P :=
  ⨅ u, ⨅ v, (Z u v false ⊓ Z u v true)ᶜ

omit [Nonempty P] in
theorem table_of_single {Z : Board κ P} (a : Batch.SingleCell Z) (p : P) :
    (table Z).atCond p :=
  (all_at ..).mpr fun u => (all_at ..).mpr fun v => fun q _ h =>
    Bool.false_ne_true (a u v false true q h.1 h.2)

def pairCells (i : ℕ) (A B : Obj P) : Board (Batch.height i) P :=
  fun x y d => linkValue i (if d then B else A) x y

theorem cells_onto (h : i ≤ m) (Z : Board (Batch.height i) P) :
    ∃ A B : Candidates (width m) P, pairCells i A.val B.val = Z := by
  obtain ⟨A,e⟩ := relation_surjective h (fun x y => Z x y false)
  obtain ⟨B,f⟩ := relation_surjective h (fun x y => Z x y true)
  refine ⟨A,B,?_⟩
  funext x y d
  cases d
  · exact congrFun (congrFun e x) y
  · exact congrFun (congrFun f x) y

theorem table_check (h : base i ≤ base m) (c : C.Ref (fun _ => Codec.carrier h))
    (A : C.Ref a) (B : C.Ref b) (hc : v c.slot = ground P (Batch.height i).ord) :
    truth (Tables.check h c A B).formula v = table (pairCells i (v A.slot) (v B.slot)) := by
  simp (disch := simp only [Language.Matrix.add_some,hc]) only [Tables.check,
    Context.Bounded.congr,Context.Domain.all,Context.Domain.up,Codec.domain,Context.Ref.up,
    Context.Bounded.neg,Context.Bounded.and,Context.Ref.link,Context.last,at_all (Batch.height i).ord,
    t_neg,t_and,truth_link,Language.Matrix.add_some,Language.Matrix.add_none]
  rfl

theorem fresh_table (h : base i ≤ base m) (C : Context m Γ) (v : C.Slot → Obj P)
    (A B : Obj P) : tableTrace (Tables.Named.fresh C h) (add (add v A) B) = pairCells i A B := by
  funext x y d
  cases d <;> rfl

theorem some_table (hi : i ≤ m) (h : base i ≤ base m) (c : C.Ref (fun _ => Codec.carrier h))
    {g : Γ → Tab i → Prop} (f : (C.extend (Tables.Rep h)).Code (fun z => g z.1 z.2.x))
    (hc : v c.slot = ground P (Batch.height i).ord) (R : Board (Batch.height i) P → Value P)
    (body : ∀ A B : Candidates (width m) P,
      table (pairCells i A.val B.val) ⊓
        cert (width m) (add (add v A.val) B.val) f.formula = R (pairCells i A.val B.val)) :
    cert (width m) v (Tables.someTable h c g f).formula = ⨆ Z, R Z := by
  simp only [Tables.someTable,Context.two,Context.Bounded.code,cert_ex _ (infinite m),
    cert_and _ (infinite m),cert_fromBounded _ (infinite m)]
  have e (A B : Candidates (width m) P) :
      truth (Tables.check h ((c.up id).up id) ((C.last id).up id)
        ((C.bind id).last id)).formula (add (add v A.val) B.val) =
          table (pairCells i A.val B.val) :=
    table_check (v := add (add v A.val) B.val) h ((c.up id).up id) ((C.last id).up id)
      ((C.bind id).last id) hc
  simp only [e,body]
  apply le_antisymm (iSup_le fun _ => iSup_le fun _ => le_iSup _ _)
  apply iSup_le
  intro Z
  obtain ⟨A,B,rfl⟩ := cells_onto hi Z
  exact le_iSup_of_le A (le_iSup_of_le B le_rfl)

end Continuum.FiniteHeight.Raised
end
