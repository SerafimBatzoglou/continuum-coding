import Continuum.ReadingSlots

/-! # The two set witnesses quantifying over a whole partial table -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
open Tower Tower.Syntax Iteration.Final BooleanTest
variable {i n : ℕ} {ρ : Cardinal.{0}}

open StationaryName

theorem relation_surjective (h : base i ≤ base m) (r : Points i → Points i → Value P) :
    ∃ x : Candidates (base m) P, relation i x.val = r := by
  let A := Tower.Full.points P i
  let D := A.prod A
  have sz : #(Points i × Points i) ≤ base m := by
    simp only [mk_prod,mk_ord_toType,lift_id,mul_eq_self (Tower.inf i)]
    exact h
  have sm : ∀ j, Packed (base m) (D.point j) :=
    fun j => Packed.pair (Tower.inf m) (packed_point h j.1) (packed_point h j.2)
  refine ⟨⟨_,D.packed_write (Tower.inf m) sz sm (Function.uncurry r)⟩,?_⟩
  funext x y
  exact congrFun (D.trace_write (Function.uncurry r)) (x,y)

def pairCells (i : ℕ) (A B : Obj P) : Tower.Eval.Cells i P :=
  fun x y d => relation i (if d then B else A) x y

theorem cells_onto (h : base i ≤ base m) (Z : Tower.Eval.Cells i P) :
    ∃ A B : Candidates (base m) P, pairCells i A.val B.val = Z := by
  obtain ⟨A,e⟩ := relation_surjective h (fun x y => Z x y false)
  obtain ⟨B,f⟩ := relation_surjective h (fun x y => Z x y true)
  refine ⟨A,B,?_⟩
  funext x y d
  cases d
  · exact congrFun (congrFun e x) y
  · exact congrFun (congrFun f x) y

theorem table_check (h : base i ≤ base m) (c : C.Ref (fun _ => Codec.carrier h))
    (A : C.Ref a) (B : C.Ref b) (hc : v c.slot = ground P (base i).ord) :
    truth (Tables.check h c A B).formula v = Tower.Full.table (pairCells i (v A.slot) (v B.slot)) := by
  simp (disch := simp only [Language.Matrix.add_some,hc]) only [Tables.check,
    Context.Bounded.congr,Context.Domain.all,Context.Domain.up,Codec.domain,Context.Ref.up,
    Context.Bounded.neg,Context.Bounded.and,Context.Ref.link,Context.last,at_all (base i).ord,
    t_neg,t_and,truth_link,Language.Matrix.add_some,Language.Matrix.add_none]
  apply Value.ext
  intro p
  rw [Tower.Full.table_iff,all_at]
  simp only [all_at]
  constructor
  · intro g q l x y s t a b
    cases s <;> cases t
    · rfl
    · exact False.elim (g x y q l ⟨a,b⟩)
    · exact False.elim (g x y q l ⟨b,a⟩)
    · rfl
  · exact fun g x y q l a => Bool.false_ne_true (g q l x y false true a.1 a.2)

theorem fresh_table (h : base i ≤ base m) (C : Context m Γ) (v : C.Slot → Obj P)
    (A B : Obj P) : tableTrace (Tables.Named.fresh C h) (add (add v A) B) = pairCells i A B := by
  funext x y d
  cases d <;> rfl

theorem some_table (h : base i ≤ base m) (c : C.Ref (fun _ => Codec.carrier h))
    {g : Γ → Tab i → Prop} (f : (C.extend (Tables.Rep h)).Code (fun z => g z.1 z.2.x))
    (hc : v c.slot = ground P (base i).ord) (R : Tower.Eval.Cells i P → Value P)
    (body : ∀ A B : Candidates (base m) P,
      Tower.Full.table (pairCells i A.val B.val) ⊓
        cert (base m) (add (add v A.val) B.val) f.formula = R (pairCells i A.val B.val)) :
    cert (base m) v (Tables.someTable h c g f).formula = ⨆ Z, R Z := by
  simp only [Tables.someTable,Context.two,Context.Bounded.code,cert_ex _ (Tower.inf m),
    cert_and _ (Tower.inf m),cert_fromBounded _ (Tower.inf m)]
  have e (A B : Candidates (base m) P) :
      truth (Tables.check h ((c.up id).up id) ((C.last id).up id)
        ((C.bind id).last id)).formula (add (add v A.val) B.val) =
          Tower.Full.table (pairCells i A.val B.val) :=
    table_check (v := add (add v A.val) B.val) h ((c.up id).up id) ((C.last id).up id)
      ((C.bind id).last id) hc
  simp only [e,body]
  apply le_antisymm (iSup_le fun _ => iSup_le fun _ => le_iSup _ _)
  apply iSup_le
  intro Z
  obtain ⟨A,B,rfl⟩ := cells_onto h Z
  exact le_iSup_of_le A (le_iSup_of_le B le_rfl)

end Continuum.FiniteHeight.Values
end
