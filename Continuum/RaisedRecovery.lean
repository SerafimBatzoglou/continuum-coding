import Continuum.RaisedSupply

/-! # Uniqueness and existence of all adjusted decoder tables on every cone -/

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

variable {T : Batch.Rows m P} {u : NodeAt 1 → Value P} {D E : Board κ P}

def EqualBoard (p : P) (D E : Board κ P) := ∀ x y b, Same p (D x y b) (E x y b)

omit [Nonempty P] in
theorem EqualBoard.down (h : EqualBoard p D E) (l : q ≤ p) : EqualBoard q D E :=
  fun x y b r d => h x y b r (d.trans l)

omit [Nonempty P] in
theorem EqualBoard.symm (h : EqualBoard p D E) : EqualBoard p E D :=
  fun x y b r d => (h x y b r d).symm

omit [Nonempty P] in
theorem EqualBoard.of_dense (h : dense p fun q => EqualBoard q D E) : EqualBoard p D E := by
  intro x y b q l
  constructor <;> intro f <;> apply Value.regular <;> intro r k
  · obtain ⟨s,d,e⟩ := h r (k.trans l)
    exact ⟨s,d,(e x y b _ le_rfl).mp (Value.down _ (d.trans k) f)⟩
  · obtain ⟨s,d,e⟩ := h r (k.trans l)
    exact ⟨s,d,(e x y b _ le_rfl).mpr (Value.down _ (d.trans k) f)⟩

theorem EqualBoard.transfer (h : EqualBoard p D E) {b : Address κ μ} {x : Bool}
    (l : q ≤ p) (a : Batch.ReadAt D b x q) : Batch.ReadAt E b x q := by
  obtain ⟨F,c,bj,cl,w⟩ := a
  refine ⟨F,c,bj,cl,?_⟩
  intro i r k m
  apply (some_at ..).mpr
  intro t d
  obtain ⟨s,j,y,col,g⟩ := (some_at ..).mp (w i r k m) t d
  exact ⟨s,j,y,col,(h i y x s (j.trans (d.trans (k.trans l)))).mp g⟩

theorem EqualBoard.visit (h : EqualBoard p D E) (b : Address κ μ) (x : Bool) :
    Same p (readValue D b x) (readValue E b x) := by
  intro q l
  constructor <;> intro f r k <;> obtain ⟨s,d,a⟩ := f r k
  · exact ⟨s,d,h.transfer (d.trans (k.trans l)) a⟩
  · exact ⟨s,d,h.symm.transfer (d.trans (k.trans l)) a⟩

theorem valid_table (r : T.Decoded) (l : n ≤ m) {Z : Board (Batch.height (n+1)) P} (eq : EqualBoard p Z (T.Z n)) : (table Z).atCond p := by
    simp only [table,all_at]
    exact fun x y q d h => Bool.false_ne_true (r.single n l x y _ _ q
      ((eq x y false q d).mp h.1) ((eq x y true q d).mp h.2))

theorem recover (r : T.Decoded) (key : ∀ j, Same p (u j) (T.key j))
    (l : n ≤ m) (Z : Board (Batch.height (n+1)) P) :
    (encodedTables u n Z).atCond p ↔ EqualBoard p Z (T.Z n) := by
  induction n generalizing p with
  | zero =>
    simp only [encodedTables,inf_at,all_at,reads_iff]
    constructor
    · intro h x y b q d
      rw [← r.base x y b]
      exact (h.2 x y b q d).trans (key _ q d)
    · intro h
      refine ⟨valid_table r l h,fun x y b q d => ?_⟩
      exact (h x y b q d).trans ((key _ q d).trans
        (iff_of_eq (congrArg (fun z : Value P => z.atCond q) (r.base x y b)))).symm
  | succ n ih =>
    have link {s : P} (Y : Board (Batch.height (n+1)) P) (eq : EqualBoard s Y (T.Z n))
        (x y b) :
        (reads (Z x y b) (readValue Y (Batch.cell (n+1) (x,y,b)))).atCond s ↔
          Same s (Z x y b) (T.Z (n+1) x y b) := by
      have a := reads_congr (x := Z x y b) (eq.visit (Batch.cell (n+1) (x,y,b))) s le_rfl
      rw [a,show readValue (T.Z n) (Batch.cell (n+1) (x,y,b)) =
        lit (T.Z (n+1) x y b) by funext c; exact r.next n l x y b c,reads_iff]
    rw [encodedTables,inf_at]
    have small := Nat.le_of_succ_le l
    constructor
    · intro h
      apply EqualBoard.of_dense
      intro q k
      obtain ⟨s,d,Y,g,v⟩ := (some_at ..).mp h.2 q k
      have e := (ih (p := s) (fun i t j => key i t (j.trans (d.trans k))) small Y).mp g
      simp only [nextTable,all_at] at v
      exact ⟨s,d,fun x y b => (link Y e x y b).mp (v x y b)⟩
    · intro h
      have e : EqualBoard p (T.Z n) (T.Z n) := fun _ _ _ _ _ => Iff.rfl
      refine ⟨valid_table r l h,pick_at (T.Z n) ⟨(ih key small _).mpr e,?_⟩⟩
      simp only [nextTable,all_at]
      exact fun x y b => (link _ e x y b).mpr (h x y b)



theorem supply_iff {C : Context (m+1) Γ} {v : C.Slot → Obj P}
    (r : T.Decoded) (lits : Batch.Arrays.LiteralValues T)
    (cap : CollectsAt (width (m+1)) P) (h : 2 ≤ m+1) {c : Cards C}
    (s : Levels c v) {a : Γ → V (m+1)} (A : C.Ref a)
    (key : (cert (width (m+1)) v (Tower.Syntax.select h c A).formula).atCond p)
    {W : Γ → Tab (m+1)} (t : Tables.Named le_rfl C W) :
    (table (tableTrace t v) ⊓
      cert (width (m+1)) v (Tower.Syntax.supply m le_rfl c A t).formula).atCond p ↔
      EqualBoard p (tableTrace t v) (T.Z m) := by
  rw [supply_value cap le_rfl s A t]
  exact recover r ((select_iff lits rfl cap h s A p).mp key) le_rfl _

end Continuum.FiniteHeight.Raised
end
