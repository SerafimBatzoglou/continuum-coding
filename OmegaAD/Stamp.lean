import OmegaAD.Refines

/-! Rational assignments in the actual two-step order. A stamp
persists under mixtures and is needed only on the active region. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Value Cardinal Set OmegaAD.Tree Neutral.Long
variable {P : Type} [Preorder P] {R : Rel P} {A : Value P} {p : P}

theorem label_size (cc : ChainCondition (Order.succ ℵ₁) P) (s : #P ≤ Forcing.Lambda) :
    #(Label P) ≤ Forcing.Lambda := by
  rw [Label,mk_option]
  exact add_le_of_le FS.inf (sheet_size cc s) (one_le_aleph0.trans FS.inf)

abbrev Code {P : Type} [Preorder P] (A : Value P) (R : Rel P) := Mix.Coding (system A R) J

namespace Code
variable (C : Code A R) {x y : Sheet P} {u v : P × Option J}

def letter (x : Sheet P) : Option J := (C.full (Mix.Name.pure (some x))).choose
theorem pure (x : Sheet P) : C.name (C.letter x) = Mix.Name.pure (some x) :=
  (C.full (Mix.Name.pure (some x))).choose_spec

def Stamp (u : P × Option J) (x : Sheet P) :=
  Live A R (some x) u.1 x ∧ C.order.le u (u.1,C.letter x)

theorem persists (e : C.order.le v u) (h : C.Stamp u x) : C.Stamp v x := by
  have d := C.order.le_trans _ _ _ e h.2
  exact ⟨h.1.down e.1,le_rfl,d.2⟩

theorem read (m : C.Stamp u x) {q} (l : q ≤ u.1) {v : Label P}
    (h : ((C.name u.2).val v).atCond q) :
    ∃ r ≤ q, ∃ w, Live A R v r w ∧ Refines w x r := by
  have k : ((C.name (C.letter x)).val (some x)).atCond q := by rw [C.pure]; exact rfl
  exact m.2.2 q l v (some x) h k q le_rfl x (m.1.down l)

theorem strict (m : C.Stamp u x) (n : C.Stamp u y) {a i b j} (l : a ≤ x.ht)
    (k : b ≤ y.ht) (e : (R a i b j).atCond u.1) : x.pay a i < y.pay b j := by
  obtain ⟨q,d,v,g⟩ := (C.name u.2).total u.1
  obtain ⟨r,f,z,h,w⟩ := C.read m d g
  obtain ⟨s,t,z',h',w'⟩ := C.read n (f.trans d) (Value.down _ f g)
  obtain rfl := Option.some.inj (h.1.symm.trans h'.1)
  rw [← w.pay _ l,← w'.pay _ k]
  exact h'.2.2.strict s le_rfl _ _ _ _ (k.trans w'.ht) (Value.down _ (t.trans (f.trans d)) e)

theorem push (j : Quiet P) (U : Ground) (h : A.atCond p)
    (n : (Rel.normal R).atCond p) (v : Label P) (a : I) :
    ∃ r ≤ p, ∃ x : Sheet P, a ≤ x.ht ∧ x.Ready R r ∧ (compare A R (some x) v).atCond r := by
  by_cases b : ∃ q ≤ p, ∃ y, Live A R v q y
  · obtain ⟨q,l,y,u⟩ := b
    obtain ⟨r,k,x,z,f,m⟩ := Sheet.boost j (Value.down _ l n) u.2.2 U a
    refine ⟨r,k.trans l,x,f,m,?_⟩
    intro s d y' t
    obtain rfl := Option.some.inj (u.1.symm.trans t.1)
    exact ⟨s,le_rfl,x,⟨rfl,A.down (d.trans (k.trans l)) h,m.down d⟩,Refines.grows z s⟩
  obtain ⟨r,k,x,_,f,m⟩ := Sheet.boost j n (Sheet.empty_good n) U a
  exact ⟨r,k,x,f,m,fun s d y t => (b ⟨s,d.trans k,y,t⟩).elim⟩

theorem cover (j : Quiet P) (U : Ground) (u : P × Option J) (h : A.atCond u.1)
    (n : (Rel.normal R).atCond u.1) (a : I) :
    ∃ v, C.order.le v u ∧ ∃ x : Sheet P, a ≤ x.ht ∧ C.Stamp v x := by
  obtain ⟨q,l,v,d⟩ := (C.name u.2).total u.1
  obtain ⟨r,k,x,f,m,g⟩ := push j U (A.down l h) (Value.down _ l n) v a
  refine ⟨(r,C.letter x),⟨k.trans l,?_⟩,x,f,⟨rfl,A.down (k.trans l) h,m⟩,
    C.order.le_refl _⟩
  intro s e w z t b
  change ((C.name (C.letter x)).val w).atCond s at t
  rw [C.pure] at t
  obtain rfl := (show some x = w from t)
  obtain rfl := (C.name u.2).single s v z (Value.down _ (e.trans k) d) b
  exact Value.down _ e g

end Code
end OmegaAD.CS
