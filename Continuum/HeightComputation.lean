import Continuum.LiftHeight

/-! # Intermediate calculations at the height of the ambient decoder -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
variable {Γ : Type*} {Δ : Type*} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
structure Computes (t : C.Term a) (v : C.Slot → Obj P) (x : Obj P) (p : P) : Prop where
  small : Packed (base m) x
  graph : ∀ z : Candidates (base m) P, ∀ q ≤ p,
    (cert (base m) (add v z.val) t.graph.formula).atCond q ↔ (z.val =ᴮ x).atCond q

variable {t : C.Term a}

theorem Computes.down (h : Computes t v x p) (l : q ≤ p) : Computes t v x q :=
  ⟨h.small,fun z r k => h.graph z r (k.trans l)⟩

theorem Computes.replace (h : Computes t v x p) (s : Packed (base m) y)
    (e : (x =ᴮ y).atCond p) : Computes t v y p := by
  refine ⟨s,fun z q l => (h.graph z q l).trans ?_⟩
  exact ⟨fun u => eq_trans u (Value.down _ l e),fun u => eq_trans u (eq_flip (Value.down _ l e))⟩

theorem Computes.congr (h : Computes t v x p) (e : ∀ γ, a γ = b γ) :
    Computes (t.congr e) v x p := ⟨h.small,h.graph⟩

theorem Computes.pull (h : Computes t v x p) (f : Δ → Γ) (r : C.Slot → D.Slot)
    (e : ∀ δ i, D.env δ (r i) = C.env (f δ) i) {w : D.Slot → Obj P}
    (hw : w ∘ r = v) : Computes (t.pull f r e) w x p := by
  refine ⟨h.small,fun z q l => ?_⟩
  have eq : add w z.val ∘ Option.map r = add v z.val := by
    rw [← hw]
    funext i
    cases i <;> rfl
  change (cert _ _ (t.graph.formula.rename (Option.map r))).atCond _ ↔ _
  rw [cert_rename,eq]
  exact h.graph z q l

theorem Computes.up {X : Type*} (h : Computes t v x p) (e : X → (V m)) (u : Obj P) :
    Computes (t.up e) (add v u) x p :=
  h.pull _ _ _ rfl

theorem Computes.keep (h : Computes t v x p) (b : Γ → (V m)) (u : Obj P) :
    Computes (t.keep b) (add v u) x p := h.pull _ _ _ rfl

theorem Computes.use (h : Computes t v x p) {b : Γ → Prop} (f : (C.given a).Code b) :
    (cert (base m) v (t.use f).formula).atCond p ↔ (cert (base m) (add v x) f.formula).atCond p := by
  have inf := aleph0_le_aleph (m : Ordinal.{0})
  change (cert _ _ (.ex (t.graph.formula.and f.formula))).atCond _ ↔ _
  rw [cert_ex _ inf,some_at]
  constructor
  · intro u
    apply Value.regular
    intro q l
    obtain ⟨r,k,z,w⟩ := u q l
    rw [cert_and _ inf] at w
    refine ⟨r,k,cert_subst _ w.2 ?_⟩
    rintro (_|j)
    · exact (h.graph z r (k.trans l)).mp w.1
    · exact eq_refl _ _
  · intro u q l
    refine ⟨q,le_rfl,⟨x,h.small⟩,?_⟩
    rw [cert_and _ inf]
    exact ⟨(h.graph ⟨x,h.small⟩ q l).mpr (eq_refl _ _),Value.down _ l u⟩

theorem ref_value (i : C.Ref a) (h : Packed (base m) (v i.slot)) (p : P) :
    Computes i.term v (v i.slot) p := by
  refine ⟨h,fun z q _ => ?_⟩
  change (cert _ _ (.fromBounded (.eq none (some i.slot)))).atCond _ ↔ _
  rw [cert_fromBounded _ (aleph0_le_aleph _),truth]
  rfl

theorem Computes.pair {u : C.Term b} (h : Computes t v x p) (g : Computes u v y p) :
    Computes (t.pair u) v (bSet.pair x y) p := by
  refine ⟨Packed.pair (aleph0_le_aleph _) h.small g.small,fun z q l => ?_⟩
  simp only [Context.Term.pair]
  rw [((h.down l).up id z.val).use,(((g.down l).up id z.val).keep _ x).use]
  simp only [Context.Ref.pair,Context.Bounded.code,cert_fromBounded _ (aleph0_le_aleph _),
    truth_pair]
  rfl

theorem succ_mem (n : Ordinal.{0}) (w : Obj P) :
    (w ∈ᴮ ground P (Order.succ n)) = (w =ᴮ ground P n ⊔ w ∈ᴮ ground P n) := by
  apply Value.ext
  intro p
  rw [mem_ground]
  constructor
  · intro h q l
    obtain ⟨u,d,a,lt,e⟩ := h q l
    rcases (Order.lt_succ_iff.mp lt).eq_or_lt with rfl|b
    · exact ⟨u,d,.inl e⟩
    · exact ⟨u,d,.inr (mem_subst (eq_flip e) (eq_refl _ _) (mem_lt b u))⟩
  · intro h q l
    obtain ⟨u,d,e|m⟩ := h q l
    · exact ⟨u,d,_,Order.lt_succ _,e⟩
    obtain ⟨r,k,a,b,e⟩ := (mem_ground ..).mp m u le_rfl
    exact ⟨r,k.trans d,a,Order.lt_succ_iff.mpr b.le,e⟩

theorem succ_graph (n : Ordinal.{0}) (z : Obj P) :
    (ground P n ∈ᴮ z ⊓ ((⨅ y : Obj P, y ∈ᴮ ground P n ⟹ y ∈ᴮ z) ⊓
      ⨅ w : Obj P, w ∈ᴮ z ⟹ (w =ᴮ ground P n ⊔ w ∈ᴮ ground P n))) =
        z =ᴮ ground P (Order.succ n) := by
  apply Value.ext
  intro p
  simp only [← succ_mem,Internal.eq_iff,inf_at,all_at,imp,imp_at]
  constructor
  · rintro ⟨a,b,d⟩ w q l
    refine ⟨d w q l,?_⟩
    rw [succ_mem]
    intro h
    apply Value.regular
    intro r k
    obtain ⟨u,g,e|m⟩ := h r k
    · exact ⟨u,g,mem_subst (eq_flip e) (eq_refl _ _) (Value.down _ (g.trans (k.trans l)) a)⟩
    · exact ⟨u,g,b w u (g.trans (k.trans l)) m⟩
  · intro h
    refine ⟨(h _ p le_rfl).mpr ?_,fun y q l m => (h _ q l).mpr ?_,
      fun w q l => (h w q l).mp⟩
    · rw [succ_mem]; exact left_at (eq_refl _ _)
    · rw [succ_mem]; exact right_at m


theorem Computes.successor {o : Ordinal.{0}} (g : Computes t v (ground P o) p)
    (small : (Order.succ o).card ≤ base m)
    (h : ∀ γ z, mem z (b γ) ↔ z = a γ ∨ mem z (a γ)) :
    Computes (t.successor h) v (ground P (Order.succ o)) p := by
  refine ⟨Packed.ground_packed (aleph0_le_aleph _) _ small,fun z q l => ?_⟩
  simp only [Context.Term.successor]
  rw [((g.down l).up id z.val).use]
  simp only [Context.Code.congr,Context.Bounded.code,cert_fromBounded _ (aleph0_le_aleph _),
      Context.Term.succTest,Context.Ref.inside,Context.Ref.subset,Context.Bounded.and,
      Context.Ref.ball,Context.Bounded.or,Context.Ref.eq,Language.Matrix.subset,truth_or,truth,
      Context.Ref.up,Context.Ref.keep,Context.known,Context.last,Language.Matrix.add_none,
      Language.Matrix.add_some]
  rw [succ_graph]

theorem small_nat (P : Type) [Preorder P] [Nonempty P] (n : ℕ) :
    Packed (base m) (ground P n) := Packed.ground_packed (aleph0_le_aleph _) _ (cardNat _)

theorem numeral_value (v : C.Slot → Obj P) (n : ℕ) (p : P) :
    Computes (Context.Term.numeral C n) v (ground P n) p := by
  induction n with
  | zero =>
    refine ⟨small_nat P _,fun z q _ => ?_⟩
    change (cert _ _ (.fromBounded (.all none (.neg (.eq none none))))).atCond q ↔ _
    rw [cert_fromBounded _ (aleph0_le_aleph _),truth,Internal.eq_iff]
    simp only [Language.Matrix.add_none,truth,bSet.bv_eq_refl,compl_top,all_at,imp,imp_at]
    have emp (y : Obj P) (r : P) : ¬ (y ∈ᴮ ground P (0 : ℕ)).atCond r := by
      intro h
      obtain ⟨_,_,b,lt,_⟩ := (mem_ground ..).mp h r le_rfl
      exact (not_lt_of_ge (by simp : ((0 : ℕ) : Ordinal) ≤ b)) lt
    exact ⟨fun h y r l => iff_of_false (h y r l) (emp y r),
      fun h y r l m => emp y r ((h y r l).mp m)⟩

  | succ n ih =>
    rw [show (↑(n+1 : ℕ) : Ordinal.{0}) = Order.succ (n : Ordinal) by
      rw [Nat.cast_succ,Order.succ_eq_add_one],Context.Term.numeral]
    exact ih.successor (by simpa only [Nat.cast_succ,Order.succ_eq_add_one]
      using (cardNat (m := m) (n+1))) _

theorem Computes.extend {X : Type*} (h : Computes t v x p)
    (R : V m → V m → X → Prop) (u w : Obj P) :
    Computes (t.extend R) (add (add v u) w) x p := h.pull _ _ _ rfl

end Continuum.FiniteHeight.Values
end
