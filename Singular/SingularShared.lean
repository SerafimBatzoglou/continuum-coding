import SingularFields
/-! A single certified site for all local record tests in a reply. -/
namespace Singular.Shared
open Continuum Continuum.Language Matrix Cardinal Ordinal Godel Read
variable {α : Type} (Q : Queries)
def comparison (k m a x y : α) :=
  let d := validM Q k m
  (d a).and (((d x).and (d y)).imp (Matrix.eq x y))

def marker := (Code.empty Slot.k).and (checkM Slot.k Slot.b Slot.x Slot.w)
def receipt := coversM Slot.k Slot.x Slot.w

section
variable (R : Matrix Slot)
def joint (k m a x y w : α) :=
  let up := fun i : α => some (some (some i))
  let e := some (some none)
  Matrix.ex w (Matrix.ex (some w) (Matrix.ex (some (some w))
    ((applyM marker e (up k) (up m) (some none)).and
      ((comparison Q (up k) (up m) (up a) (up x) (up y)).and
        (applyM R (up a) (up x) (up x) none)))))

def matrix (q : Ask → α) (p : Reply → α) :=
  let fresh := (Matrix.subset (p .real) (q .o)).and (Matrix.mem (p .real) (q .collection)).neg
  let hit := joint Q R (q .k) (p .escape) (p .index) (q .x) (q .y) (p .witness)
  (guardM (q .o) (q .s) (q .k) (q .u)).imp
    ((escapeM (q .s) (p .escape)).or (fresh.and hit))

def tau : PiTwo Ask Reply := ⟨matrix Q R Sum.inl Sum.inr⟩

def Joint (k m a x y w : V) :=
  ∃ e ∈ w.val, ∃ t ∈ w.val, ∃ h ∈ w.val, e = ∅ ∧
    (k.val.IsOrdinal ∧ ∃ U ∈ t, ∃ F ∈ t, Trace U e F k.val m.val) ∧
    (Valid Q k.val m.val a.val ∧
      (Valid Q k.val m.val x.val ∧ Valid Q k.val m.val y.val → x = y)) ∧
    R.eval belongs (slots a.val x.val x.val h)

theorem jointEval (k m a x y w : α) (s : α → V) :
    (joint Q R k m a x y w).eval mem s ↔ Joint Q R (s k) (s m) (s a) (s x) (s y) (s w) := by
  refine (Matrix.absolute closed _ _).trans ?_
  simp only [joint,Joint,eval_ex,applyEval,run,marker,Code.empty,eval_all,eval_neg,
    eval_eq,not_true_eq_false,eval_and,checkEval,comparison,validEval,eval_imp,add_none,
    add_some,belongs,empty_iff,Function.comp_apply,Subtype.ext_iff,slots,and_assoc]

theorem bodyEval (q : Ask → V) (p : Reply → V) :
    (tau Q R).body.eval mem (Sum.elim q p) ↔
    (Guard mem (q .o) (q .s) (q .k) (q .u) →
      Escape mem (q .s) (p .escape) ∨
      (Checks.Subset mem (p .real) (q .o) ∧ ¬mem (p .real) (q .collection)) ∧
      Joint Q R (q .k) (p .escape) (p .index) (q .x) (q .y) (p .witness)) := by
  simp [tau,matrix,guardM,stepM,escapeM,Guard,Step,Escape,jointEval]

end

theorem pack (a x y : V) :
    (∃ m w, Joint Q receipt top m a x y w) ↔ Code.Works (test Q) a ∧
      (Code.Works (test Q) x ∧ Code.Works (test Q) y → x = y) ∧ ClassOf a.val x.val := by
  rw [works,works,works]
  constructor
  · rintro ⟨m,w,e,_,t,_,h,hmem,rfl,⟨o,_,_,_,_,tr⟩,d,v⟩
    have eq : m.val = site K := stageUnique tr o
    rw [eq] at d
    let c : V := ⟨h,w.property.mem hmem⟩
    have g : Subtype.val ∘ slots a x x c = slots a.val x.val x.val h := by
      funext i
      cases i <;> rfl
    exact ⟨d.1,d.2,(atSingular _ _).mp
      ⟨c,(Matrix.absolute closed _ _).mpr (by rw [g]; exact v)⟩⟩
  · rintro ⟨d,u,r⟩
    obtain ⟨h,v⟩ := (atSingular a x).mpr r
    have inf : ℵ₀ ≤ K := aleph0_le_aleph _
    have o : top.val.IsOrdinal := ZFSet.isOrdinal_toZFSet _
    have cap : Height.At (Order.succ K) top.val := by rw [← height]; exact top.property
    obtain ⟨M,t,e,c⟩ := smallTrace inf ⟨∅,smallEmpty inf⟩ ⟨_,cap⟩ o
    have into (z : Height.H (Order.succ K)) : Inside z.val := by
      rw [height]
      exact z.property
    let m : V := ⟨M.val,into M⟩
    let l : V := ⟨t.val,into t⟩
    let z : V := ⟨∅,into ⟨∅,smallEmpty inf⟩⟩
    let data : Fin 3 → V := ![z,l,h]
    obtain ⟨w,b⟩ := collect data (mk_lt_aleph0.le.trans inf)
    refine ⟨m,w,∅,(b z).mpr ⟨0,rfl⟩,t.val,(b l).mpr ⟨1,rfl⟩,h.val,(b h).mpr ⟨2,rfl⟩,
      rfl,⟨o,c⟩,?_,?_⟩
    · have eq : m.val = site K := e
      rw [eq]
      exact ⟨d,u⟩
    · have g : Subtype.val ∘ slots a x x h = slots a.val x.val x.val h.val := by
        funext i
        cases i <;> rfl
      rw [← g]
      exact (Matrix.absolute closed _ _).mp v

theorem semantic :
    (tau Q receipt).holds mem ↔ Godel.Meaning (test Q) := by
  constructor
  · intro h
    obtain ⟨s,u,g,no⟩ := valid
    have replies (Y x y : V) : ∃ p : Reply → V,
        (Checks.Subset mem (p .real) zero ∧ ¬mem (p .real) Y) ∧
        Joint Q receipt top (p .escape) (p .index) x y (p .witness) := by
      obtain ⟨p,t⟩ := h (question zero s top u Y zero x y zero zero)
      exact ⟨p,((bodyEval Q receipt _ _).mp t g).resolve_left (no _)⟩
    refine ⟨fun Y => ?_,?_,fun x => ?_⟩
    · obtain ⟨p,m,_⟩ := replies Y zero zero
      exact ⟨_,m⟩
    · intro x y dx dy
      obtain ⟨p,_,v⟩ := replies zero x y
      exact ((pack Q _ _ _).mp ⟨_,_,v⟩).2.1 ⟨dx,dy⟩
    · obtain ⟨p,_,v⟩ := replies zero x zero
      obtain ⟨d,_,c⟩ := (pack Q _ _ _).mp ⟨_,_,v⟩
      exact ⟨_,d,c⟩
  · rintro ⟨fresh,one,cover⟩ q
    by_cases esc : ∃ f, Escape mem (q .s) f
    · obtain ⟨f,hf⟩ := esc
      exact ⟨answer f zero zero zero,(bodyEval Q receipt _ _).mpr fun _ => Or.inl hf⟩
    obtain ⟨z,hz⟩ := fresh (q .collection)
    obtain ⟨a,d,c⟩ := cover (q .x)
    obtain ⟨m,w,t⟩ := (pack Q a (q .x) (q .y)).mpr ⟨d,fun h => one _ _ h.1 h.2,c⟩
    refine ⟨answer m z a w,(bodyEval Q receipt _ _).mpr fun g => Or.inr ?_⟩
    obtain ⟨o,k⟩ := identify g (not_exists.mp esc)
    rw [o,k]
    exact ⟨hz,t⟩

theorem equivalent :
    (tau Q receipt).holds (Rel (Height.At (ℵ_ (ω+1)))) ↔
    (Read.formula Q).holds (Rel (Height.At (ℵ_ (ω+1)))) := by
  refine Iff.trans ?_ (Godel.actual (test Q)).symm
  rw [← succ_aleph,← height]
  exact semantic Q

theorem plateau (h : (tau Q receipt).holds (Rel (Height.At (ℵ_ (ω+1))))) :
    ∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ K → 2 ^ ν = ℵ_ (ω+1) :=
  Godel.plateau _ ((equivalent Q).mp h)

end Singular.Shared
