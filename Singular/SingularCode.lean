import SingularSentence
/-! The first position of the graph singles out the predicate. Other
    positive positions give its indexed hierarchy. Both checks are
    literal bounded formulas with no set constants. -/
namespace Singular.Code
open Continuum Continuum.Language Cardinal Ordinal
variable (D R : Matrix Slot)

def empty {α : Type} (b : α) : Matrix α := Matrix.all b (Matrix.eq none none).neg
def EmptyAt (b : V) := ∀ x, mem x b → False

def decoder : Matrix Slot :=
  let slot_k := Slot.k
  let slot_x := Slot.x
  let slot_w := Slot.w
  let slot_b := Slot.b
  let s := empty slot_b
  let first := s.and (D.rename (slots slot_k slot_x slot_x slot_w))
  let up := fun t : Slot => some (some (some t))
  let a := some (some none)
  let last := Matrix.ex slot_w (Matrix.ex (some slot_w) (Matrix.ex (some (some slot_w))
    ((D.rename (slots (up slot_k) a a (some none))).and (R.rename (slots a (up slot_b) (up slot_x) none)))))
  first.or (s.neg.and last)

def Works (a : V) := ∃ w, D.eval mem (slots top a a w)
def AtRank (a b x : V) :=
  Checks.Ord mem b ∧ ¬EmptyAt b ∧ ∃ t, R.eval mem (slots a b x t)

theorem normal (b x : V) : Emits (decoder D R) b x ↔
    (Checks.Ord mem b ∧ EmptyAt b ∧ Works D x) ∨
    (∃ a, Works D a ∧ AtRank R a b x) := by
  have eq {α : Type} (g : α → V) (a b c d : α) :
      g ∘ slots a b c d = slots (g a) (g b) (g c) (g d) := by
    funext j
    cases j <;> rfl
  have test (w : V) :
      (decoder D R).eval mem (slots top b x w) ↔
        (EmptyAt b ∧ D.eval mem (slots top x x w)) ∨
        (¬EmptyAt b ∧ ∃ a, mem a w ∧ ∃ v, mem v w ∧ ∃ t, mem t w ∧
          D.eval mem (slots top a a v) ∧ R.eval mem (slots a b x t)) := by
    simp only [decoder,empty,EmptyAt,Matrix.eval_or,Matrix.eval_and,Matrix.eval_neg,
      Matrix.eval_all,Matrix.eval_eq,Matrix.eval_rename,Matrix.eval_ex,
      Matrix.add_some,Matrix.add_none,eq,slots,not_true_eq_false]
  constructor
  · rintro ⟨w,o,h⟩
    rcases (test w).mp h with ⟨e,d⟩|⟨ne,a,_,v,_,t,_,d,r⟩
    · exact Or.inl ⟨o,e,w,d⟩
    · exact Or.inr ⟨a,⟨v,d⟩,o,ne,t,r⟩
  · rintro (⟨o,e,w,d⟩|⟨a,⟨v,d⟩,o,e,t,r⟩)
    · exact ⟨w,o,(test _).mpr (Or.inl ⟨e,d⟩)⟩
    · let data : Fin 3 → V := ![a,v,t]
      obtain ⟨w,m⟩ := collect data (mk_lt_aleph0.le.trans (aleph0_le_aleph _))
      exact ⟨w,o,(test _).mpr (Or.inr ⟨e,a,(m _).mpr ⟨0,rfl⟩,v,(m _).mpr ⟨1,rfl⟩,
        t,(m _).mpr ⟨2,rfl⟩,d,r⟩)⟩

def Demands : Prop :=
  (∀ Y, ∃ z, Checks.Subset mem z zero ∧ ¬mem z Y) ∧
  (∀ a a', Works D a → Works D a' → a = a') ∧
  (∀ x, ∃ a, Works D a ∧ (x = a ∨ ∃ b, AtRank R a b x))

theorem emptyOrdinal : ∃ b, Checks.Ord mem b ∧ EmptyAt b := by
  have h : (0 : Ordinal.{0}).card ≤ K := by simp
  refine ⟨ord _ h,ord_valid,?_⟩
  intro x hx
  obtain ⟨c,lt,_⟩ := member_ord hx
  exact (not_lt_of_ge (show 0 ≤ c from bot_le)) lt

theorem meaning (single : ∀ a b x y, AtRank R a b x → AtRank R a b y → x = y) :
    (sentence (decoder D R)).holds (Rel (Height.At (ℵ_ (ω+1)))) ↔ Demands D R := by
  rw [actualH]
  obtain ⟨b₀,o,e⟩ := emptyOrdinal
  have start (x : V) (d : Works D x) := (normal D R b₀ x).mpr (Or.inl ⟨o,e,d⟩)
  constructor
  · rintro ⟨fresh,hit,one⟩
    refine ⟨fresh,fun a a' d d' => one _ _ _ (start a d) (start a' d'),fun x => ?_⟩
    obtain ⟨b,h⟩ := hit x
    rcases (normal D R b x).mp h with ⟨_,_,d⟩|⟨a,d,k⟩
    · exact ⟨x,d,Or.inl rfl⟩
    · exact ⟨a,d,Or.inr ⟨b,k⟩⟩
  · rintro ⟨fresh,one,hit⟩
    refine ⟨fresh,fun x => ?_,?_⟩
    · obtain ⟨a,d,rfl|⟨b,h⟩⟩ := hit x
      · exact ⟨_,start _ d⟩
      · exact ⟨b,(normal D R b x).mpr (Or.inr ⟨_,d,h⟩)⟩
    · intro b x y u v
      rcases (normal D R b x).mp u with ⟨_,j,d⟩|⟨a,d,f⟩ <;>
        rcases (normal D R b y).mp v with ⟨_,k,d'⟩|⟨a',d',g⟩
      · exact one _ _ d d'
      · exact (g.2.1 j).elim
      · exact (f.2.1 k).elim
      · have eq := one _ _ d d'
        subst a'
        exact single _ _ _ _ f g
end Singular.Code
