import SingularStageCount
import SingularRecord
/-! A single coverage compiler. The second local matrix is now fixed
    by the ten-operation hierarchy. Only the forest test is supplied. -/
namespace Singular.Godel
open Continuum Continuum.Language Matrix Cardinal Ordinal
open Singular.Code
variable {α : Type} (D : Matrix Slot)
def acceptM (k x w : α) := D.rename (slots k x x w)
def cslots (a x t : α) : Bool ⊕ Unit → α :=
  Sum.elim (fun b => if b then x else a) (fun _ => t)

def hitM (k a x z : α) :=
  let up := fun j : α => some (some j)
  Matrix.ex z (Matrix.ex (some z)
    ((acceptM D (up k) (up a) (some none)).and
      (coverTest.rename (cslots (up a) (up x) none))))

def body (q : Ask → α) (p : Reply → α) :=
  let tests := acceptM D (q .k)
  let fresh := (Matrix.subset (p .real) (q .o)).and (Matrix.mem (p .real) (q .collection)).neg
  let hit := hitM D (q .k) (p .index) (q .x) (p .witness)
  let one := ((tests (q .x) (q .w)).and (tests (q .y) (q .v))).imp (Matrix.eq (q .x) (q .y))
  (guardM (q .o) (q .s) (q .k) (q .u)).imp
    ((escapeM (q .s) (p .escape)).or (fresh.and (hit.and one)))

def sentence : PiTwo Ask Reply := ⟨body D Sum.inl Sum.inr⟩
def Test (k x w : V) := D.eval mem (slots k x x w)
def Covers (a x t : V) := coverTest.eval mem (Sum.elim (duoArgs a x) (fun _ => t))
def Hit (k a x z : V) :=
  ∃ w, mem w z ∧ ∃ t, mem t z ∧ Test D k a w ∧ Covers a x t

theorem hitEval (k a x z : α) (v : α → V) :
    (hitM D k a x z).eval mem v ↔ Hit D (v k) (v a) (v x) (v z) := by
  have u (w t) : add (add v w) t ∘ slots (some (some k)) (some (some a)) (some (some a))
      (some none) = slots (v k) (v a) (v a) w := by funext i; cases i <;> rfl
  have c (w t) : add (add v w) t ∘ cslots (some (some a)) (some (some x)) none =
      Sum.elim (duoArgs (v a) (v x)) (fun _ => t) := by
    funext j
    rcases j with (_|_)|_ <;> rfl
  simp only [Hit,Test,Covers,hitM,acceptM,eval_ex,eval_and,eval_rename,add_some,c,u]

theorem bodyEval (q : Ask → V) (p : Reply → V) :
    (sentence D).body.eval mem (Sum.elim q p) ↔
    (Guard mem (q .o) (q .s) (q .k) (q .u) →
      Escape mem (q .s) (p .escape) ∨
      (Checks.Subset mem (p .real) (q .o) ∧ ¬mem (p .real) (q .collection)) ∧
      Hit D (q .k) (p .index) (q .x) (p .witness) ∧
      (Test D (q .k) (q .x) (q .w) ∧ Test D (q .k) (q .y) (q .v) → q .x = q .y)) := by
  have comp {β : Type} (g : β → V) (a b c d : β) :
      g ∘ slots a b c d = slots (g a) (g b) (g c) (g d) := by
    funext i
    cases i <;> rfl
  simp [sentence,body,guardM,stepM,escapeM,acceptM,Guard,Step,Escape,Test,comp,hitEval]

theorem hit_iff (a x : V) :
    (∃ z, Hit D top a x z) ↔ Works D a ∧ ClassOf a.val x.val := by
  have aux (P : Z → Prop) (e : P = Height.At (Order.succ K)) (u v : Subtype P) :
      (∃ w, coverTest.eval (Rel P) (Sum.elim (duoArgs u v) (fun _ => w))) ↔
      ClassOf u.val v.val := by
    subst P
    exact condensation (aleph0_le_aleph _) _ _
  constructor
  · rintro ⟨_,w,_,t,_,d,c⟩
    exact ⟨⟨w,d⟩,(aux Inside height a x).mp ⟨t,c⟩⟩
  · rintro ⟨⟨w,d⟩,h⟩
    obtain ⟨t,c⟩ := (aux Inside height a x).mpr h
    obtain ⟨p,q,_⟩ := duo_valid w t
    exact ⟨_,_,p,_,q,d,c⟩

def Meaning :=
  (∀ Y, ∃ z, Checks.Subset mem z zero ∧ ¬mem z Y) ∧
  (∀ a a', Works D a → Works D a' → a = a') ∧
  (∀ x : V, ∃ a : V, Works D a ∧ ClassOf a.val x.val)

theorem semantic : (sentence D).holds mem ↔ Meaning D := by
  constructor
  · intro h
    obtain ⟨s,u,g,no⟩ := valid
    have replies (Y x y w v : V) : ∃ p : Reply → V,
        (Checks.Subset mem (p .real) zero ∧ ¬mem (p .real) Y) ∧
        Hit D top (p .index) x (p .witness) ∧
        (Test D top x w ∧ Test D top y v → x = y) := by
      obtain ⟨p,t⟩ := h (question zero s top u Y zero x y w v)
      exact ⟨p,((bodyEval D _ _).mp t g).resolve_left (no _)⟩
    refine ⟨fun Y => ?_,?_,fun x => ?_⟩
    · obtain ⟨p,m,_⟩ := replies Y zero zero zero zero
      exact ⟨_,m⟩
    · rintro x y ⟨w,d⟩ ⟨v,e⟩
      obtain ⟨_,_,_,a⟩ := replies zero x y w v
      exact a ⟨d,e⟩
    · obtain ⟨p,_,t,_⟩ := replies zero x zero zero zero
      exact ⟨_,(hit_iff D _ _).mp ⟨_,t⟩⟩
  · rintro ⟨fresh,one,cover⟩ q
    by_cases esc : ∃ f, Escape mem (q .s) f
    · obtain ⟨f,hf⟩ := esc
      exact ⟨answer f zero zero zero,(bodyEval D _ _).mpr fun _ => Or.inl hf⟩
    obtain ⟨z,hz⟩ := fresh (q .collection)
    obtain ⟨a,d,c⟩ := cover (q .x)
    obtain ⟨w,t⟩ := (hit_iff D a _).mpr ⟨d,c⟩
    refine ⟨answer zero z a w,(bodyEval D _ _).mpr fun g => Or.inr ?_⟩
    obtain ⟨o,k⟩ := identify g (not_exists.mp esc)
    rw [o,k]
    exact ⟨hz,t,fun h => one _ _ ⟨_,h.1⟩ ⟨_,h.2⟩⟩

theorem actual : (sentence D).holds (Rel (Height.At (ℵ_ (ω+1)))) ↔ Meaning D := by
  rw [← succ_aleph,← height]
  exact semantic D

theorem plateau (h : (sentence D).holds (Rel (Height.At (ℵ_ (ω+1))))) :
    ∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ K → 2 ^ ν = ℵ_ (ω+1) := by
  obtain ⟨fresh,one,cover⟩ := (actual D).mp h
  obtain ⟨A,d,_⟩ := cover top
  have all (x : Subsets top) : ClassOf A.val x.val.val := by
    obtain ⟨B,e,c⟩ := cover x.val
    exact one B A e d ▸ c
  intro ν lo hi
  have low := (fresh_iff _).mp fresh
  rw [zero_card] at low
  rw [← succ_aleph]
  exact le_antisymm ((power_le_power_left two_ne_zero hi).trans (count A all))
    (low.trans (power_le_power_left two_ne_zero lo))
end Singular.Godel
