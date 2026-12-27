import SingularSite
/-! The stored A is checked directly, using four local relations on
constructible ordinals. No order on extensions or branch witness is a
parameter of the resulting sentence. -/
namespace Singular.Read
open Continuum Continuum.Language Matrix Godel Cardinal
variable {α : Type}
structure Queries where
  good : Matrix Slot
  need : Matrix Slot
  answer : Matrix Slot
  reject : Bool → Matrix Slot

def applyM (P : Matrix Slot) (m x y z : α) := P.rename (slots m x y z)
def run (P : Matrix Slot) (m x y z : Z) := P.eval belongs (slots m x y z)
theorem applyEval (P : Matrix Slot) (m x y z : α) (s : α → Z) :
    (applyM P m x y z).eval belongs s ↔ run P (s m) (s x) (s y) (s z) := by
  have eq : s ∘ slots m x y z = slots (s m) (s x) (s y) (s z) := by
    funext i
    cases i <;> rfl
  rw [applyM,eval_rename,eq,run]

variable (Q : Queries)
def validM (k m a : α) :=
  let up := fun j : α => some (some j)
  let lift := fun j : α => some (some (some j))
  let x := some (some none)
  let no := fun v => (applyM (Q.reject v) (lift m) x (some none) none).neg
  let side := Matrix.mem x (lift a)
  let ok := (Matrix.subset a k).and
    (Matrix.all a (applyM Q.good (some m) none none none))
  let hit := Matrix.all k ((applyM Q.need (some m) none none none).imp
    (Matrix.ex (some a) (applyM Q.answer (up m) (some none) none none)))
  let consistent := Matrix.all k (Matrix.all (some a) (Matrix.all (up a)
    ((side.imp (no true)).and (side.neg.imp (no false)))))
  ok.and (hit.and consistent)

def Valid (k m a : Z) :=
  (a ⊆ k ∧ ∀ x ∈ a, run Q.good m x x x) ∧
  (∀ x ∈ k, run Q.need m x x x → ∃ y ∈ a, run Q.answer m x y y) ∧
  ∀ x ∈ k, ∀ y ∈ a, ∀ z ∈ a,
    (x ∈ a → ¬run (Q.reject true) m x y z) ∧
    (x ∉ a → ¬run (Q.reject false) m x y z)

theorem validEval (k m a : α) (s : α → Z) :
    (validM Q k m a).eval belongs s ↔ Valid Q (s k) (s m) (s a) := by
  simp only [validM,Valid,eval_and,eval_subset,eval_all,applyEval,eval_ex,eval_neg,
    eval_imp,eval_mem,add_some,add_none,belongs]
  rfl

def testM (k a w : α) :=
  let up := fun j : α => some (some (some j))
  Matrix.ex w (Matrix.ex (some w) (Matrix.ex (some (some w))
    ((Code.empty (some (some none))).and
      ((checkM (some (some none)) (up k) (some none) none).and
        (validM Q (up k) (some none) (up a))))))

def test := testM Q Slot.k Slot.x Slot.w
def formula := Godel.sentence (test Q)

theorem empty_iff (b : Z) : (∀ x ∈ b, False) ↔ b = ∅ := by
  constructor
  · intro h
    exact ZFSet.ext fun x => ⟨fun t => (h x t).elim,fun t => (ZFSet.notMem_empty x t).elim⟩
  · rintro rfl x k
    exact ZFSet.notMem_empty x k

theorem testEval (k a w : α) (s : α → Z) :
    (testM Q k a w).eval belongs s ↔ ∃ e ∈ s w, ∃ m ∈ s w, ∃ t ∈ s w,
      e = ∅ ∧ ((s k).IsOrdinal ∧ ∃ U ∈ t, ∃ F ∈ t, Trace U e F (s k) m) ∧
      Valid Q (s k) m (s a) := by
  simp only [testM,eval_ex,Code.empty,eval_all,eval_neg,eval_eq,not_true_eq_false,
    eval_and,checkEval,validEval,add_none,add_some,belongs,empty_iff]

theorem existsTest (k a : Z) :
    (∃ w, (test Q).eval belongs (slots k a a w)) ↔
      k.IsOrdinal ∧ Valid Q k (stage ∅ k) a := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨e,_,m,_,_,_,rfl,⟨o,_,_,_,_,p⟩,v⟩ := (testEval Q _ _ _ _).mp h
    exact ⟨o,stageUnique p o ▸ v⟩
  · rintro ⟨o,d⟩
    obtain ⟨t,u⟩ := (certificate ∅ k (stage ∅ k)).mpr ⟨o,rfl⟩
    exact ⟨{∅,stage ∅ k,t},(testEval Q _ _ _ _).mpr
      ⟨∅,by simp [slots],_,by simp [slots],t,by simp [slots],rfl,u,d⟩⟩

theorem works (a : V) : Code.Works (test Q) a ↔ Valid Q top.val (site K) a.val := by
  have eq (w : V) :
      Subtype.val ∘ slots top a a w = slots top.val a.val a.val w.val := by
    funext i
    cases i <;> rfl
  constructor
  · rintro ⟨w,h⟩
    have t := ((test Q).absolute closed _).mp h
    rw [eq] at t
    exact ((existsTest Q _ _).mp ⟨_,t⟩).2
  · intro h
    have inf : ℵ₀ ≤ K := aleph0_le_aleph _
    have o : top.val.IsOrdinal := ZFSet.isOrdinal_toZFSet _
    have cap : Height.At (Order.succ K) top.val := by rw [← height]; exact top.property
    obtain ⟨M,t,e,c⟩ := smallTrace inf ⟨∅,smallEmpty inf⟩ ⟨_,cap⟩ o
    have into (z : Height.H (Order.succ K)) : Inside z.val := by
      rw [height]
      exact z.property
    let m : V := ⟨M.val,into M⟩
    let u : V := ⟨t.val,into t⟩
    let z : V := ⟨∅,into ⟨∅,smallEmpty inf⟩⟩
    let data : Fin 3 → V := ![z,m,u]
    obtain ⟨w,d⟩ := collect data (mk_lt_aleph0.le.trans inf)
    refine ⟨w,((test Q).absolute closed _).mpr ?_⟩
    rw [eq]
    have v : Valid Q top.val M.val a.val := by rw [e]; exact h
    exact (testEval Q _ _ _ _).mpr
      ⟨∅,(d z).mpr ⟨0,rfl⟩,M.val,(d m).mpr ⟨1,rfl⟩,t.val,(d u).mpr ⟨2,rfl⟩,rfl,⟨o,c⟩,v⟩

end Singular.Read
