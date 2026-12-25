import Continuum.HeightImagesValue

/-! # Products, sums and restrictions on sets of bounded hereditary size -/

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
abbrev Operation (f : (V m) → (V m) → (V m) → Prop) :=
  ∀ {Δ : Type 1} {D : Context m Δ} {a b d : Δ → (V m)}, D.Ref a → D.Ref b → D.Ref d →
    D.Code (fun γ => f (a γ) (b γ) (d γ))

structure Realizes {f : (V m) → (V m) → (V m) → Prop} (check : Operation f)
    (compute : Obj P → Obj P → Obj P → Value P) : Prop where
  eval : ∀ {Δ : Type 1} {D : Context m Δ} {a b d : Δ → (V m)}
    (A : D.Ref a) (B : D.Ref b) (Z : D.Ref d) (v : D.Slot → Obj P),
    cert (base m) v (check A B Z).formula = compute (v A.slot) (v B.slot) (v Z.slot)
  unique : ∀ {x y z w : Obj P} {p : P},
    (compute x y z).atCond p → (compute x y w).atCond p → (z =ᴮ w).atCond p

variable {f : (V m) → (V m) → (V m) → Prop} {check : Operation f} {compute : Obj P → Obj P → Obj P → Value P}

abbrev tripleCtx (m : ℕ) : Context m ((V m) × (V m) × (V m)) :=
  ⟨Option Bool,fun z i => i.elim z.2.2 (fun b => if b then z.2.1 else z.1)⟩

theorem Realizes.ground_check (r : Realizes check compute) {A B Z : (V m)} (h : f A B Z)
    (p : P) : (compute (liftV P A) (liftV P B) (liftV P Z)).atCond p := by
  let i : (tripleCtx m).Ref Prod.fst := ⟨some false,fun _ => rfl⟩
  let j : (tripleCtx m).Ref (fun z => z.2.1) := ⟨some true,fun _ => rfl⟩
  let k : (tripleCtx m).Ref (fun z => z.2.2) := ⟨none,fun _ => rfl⟩
  have t := cert_ground _ _ (((check i j k).correct (A,B,Z)).mpr h) p
  rw [r.eval i j k] at t
  exact t

theorem Computes.two (r : Realizes check compute)
    (valid : ∀ γ z, f (a γ) (b γ) z ↔ z = d γ)
    {A B Z : (V m)} {s : C.Term a} {t : C.Term b}
    (ms : Computes s v (liftV P A) p) (n : Computes t v (liftV P B) p)
    (h : f A B Z) : Computes (s.computeTwo t f check valid) v (liftV P Z) p := by
  refine ⟨liftV_packed _,fun z q l => ?_⟩
  let a' := fun z : Γ × (V m) => a z.1
  let b' := fun z : Γ × (V m) => b z.1
  let A' := ((C.bind id).known a').keep b'
  let B' := ((C.bind id).given a').known b'
  let Z' := ((C.last id).keep a').keep b'
  let w := fun x : Obj P => add (add (add v x) (liftV P A)) (liftV P B)
  simp only [Context.Term.computeTwo]
  rw [((ms.down l).up id z.val).use,(((n.down l).up id z.val).keep a' (liftV P A)).use]
  change (cert (base m) (w z.val) (check A' B' Z').formula).atCond q ↔ _
  have g := r.ground_check h q
  constructor
  · rw [r.eval A' B' Z']
    exact fun u => r.unique u g
  · intro e
    have t : (cert (base m) (w (liftV P Z)) (check A' B' Z').formula).atCond q := by
      rw [r.eval A' B' Z']; exact g
    refine cert_subst _ t ?_
    rintro (_|(_|(_|i)))
    · exact eq_refl _ _
    · exact eq_refl _ _
    · exact eq_flip e
    · exact eq_refl _ _

theorem product_realizes (P : Type) [Preorder P] [Nonempty P] :
    Realizes (m := m) (f := Context.Term.Product) Context.Term.productCheck (rectangle (P := P)) where
  eval := by
    intro Δ D a b d A B Z v
    simp only [Context.Term.productCheck,Context.Bounded.code,cert_fromBounded _ (aleph0_le_aleph _),
      Context.Ref.bex,Context.Bounded.and,Context.Ref.ball,Context.Ref.pair,Context.Ref.up,
      Context.last,truth_exists,truth_pair,truth,Language.Matrix.add_none,Language.Matrix.add_some,
      exists_equal,rectangle]
  unique := by
    intro A B Z W p m n
    exact (Internal.eq_iff ..).mpr fun _ _ l => ⟨rectangle_inclusion m n l,rectangle_inclusion n m l⟩

theorem sum_realizes (P : Type) [Preorder P] [Nonempty P] :
    Realizes (m := m) (f := fun x y => Tagged.SumTest x y (nat 0) (nat 1)) Tagged.check (sumSet (P := P)) where
  eval := by
    intro Δ D a b d A B Z v
    apply Value.ext
    intro p
    simp only [Tagged.check]
    rw [(numeral_value v 0 p).use,
      (numeral_value (C := D.given (fun _ => nat 0)) (add v (ground P (0 : ℕ))) 1 p).use]
    simp only [Tagged.raw,Context.Bounded.code,cert_fromBounded _ (aleph0_le_aleph _),
      Context.Ref.bex,Context.Bounded.and,Context.Bounded.or,Context.Ref.ball,Context.Ref.pair,
      Context.Ref.up,Context.Ref.keep,Context.known,Context.last,truth_exists,truth_pair,truth_or,
      truth,Language.Matrix.add_none,Language.Matrix.add_some,exists_equal,sumSet,tagged,tag]
  unique := by
    intro A B Z W p m n
    exact (Internal.eq_iff ..).mpr fun _ _ l => ⟨sum_inclusion m n l,sum_inclusion n m l⟩

def restrictValue (r : Binary P) (A B Z : Obj P) :=
  (⨅ x : Obj P, x ∈ᴮ Z ⟹ x ∈ᴮ A) ⊓
    ⨅ x : Obj P, x ∈ᴮ A ⟹ agree (x ∈ᴮ Z) (r x B)

theorem restrict_inclusion {A B Z W z : Obj P} {r : Binary P}
    (s : (restrictValue r A B Z).atCond p) (t : (restrictValue r A B W).atCond p)
    (l : q ≤ p) (u : (z ∈ᴮ Z).atCond q) : (z ∈ᴮ W).atCond q := by
  have m := (imp_at ..).mp ((all_at ..).mp s.1 z) q l u
  have a := (imp_at ..).mp ((all_at ..).mp s.2 z) q l m
  have b := (imp_at ..).mp ((all_at ..).mp t.2 z) q l m
  exact (imp_at ..).mp b.2 q le_rfl ((imp_at ..).mp a.1 q le_rfl u)

theorem restrict_realizes {R : BRel m} {r : Binary P} (rd : Reads R r) :
    Realizes (f := Context.Term.Restriction R) (Context.Term.restrictionCheck R)
      (restrictValue r) where
  eval := by
    intro Δ D a b d A B Z v
    unfold Reads at rd
    simp only [Context.Term.restrictionCheck,Context.Bounded.code,
      cert_fromBounded _ (aleph0_le_aleph _),Context.Ref.subset,Context.Bounded.and,
      Context.Ref.ball,Context.Bounded.iff,Context.Bounded.congr,Context.Bounded.imp,
      Context.Ref.inside,rd,Context.Ref.up,Context.last,Language.Matrix.subset,
      truth_imp,truth,Language.Matrix.add_none,Language.Matrix.add_some]
    rfl
  unique := by
    intro A B Z W p s t
    exact (Internal.eq_iff ..).mpr fun _ _ l => ⟨restrict_inclusion s t l,restrict_inclusion t s l⟩

def maxCheck : Operation (Context.Term.MaxTest (height := m)) := by
  intro Δ D x y z l r u
  exact (((l.inside r).and (u.eq r)).or ((l.inside r).neg.and (u.eq l))).code

def maxValue (A B Z : Obj P) :=
  (A ∈ᴮ B ⊓ Z =ᴮ B) ⊔ ((A ∈ᴮ B)ᶜ ⊓ Z =ᴮ A)

theorem maximum_realizes (P : Type) [Preorder P] [Nonempty P] :
    Realizes (m := m) maxCheck (maxValue (P := P)) where
  eval := by
    intro Δ D a b d A B Z v
    simp only [maxCheck,Context.Bounded.code,cert_fromBounded _ (aleph0_le_aleph _),
      Context.Bounded.or,Context.Bounded.and,Context.Bounded.neg,Context.Ref.inside,
      Context.Ref.eq,truth_or,truth,maxValue]
  unique := by
    intro A B Z W p s t
    apply Value.regular
    intro q l
    obtain ⟨r,k,h|h⟩ := s q l <;> obtain ⟨u,g,b|b⟩ := t r (k.trans l)
    · exact ⟨u,g.trans k,eq_trans (Value.down _ g h.2) (eq_flip b.2)⟩
    · exact False.elim (b.1 u le_rfl (Value.down _ g h.1))
    · exact False.elim (h.1 u g b.1)
    · exact ⟨u,g.trans k,eq_trans (Value.down _ g h.2) (eq_flip b.2)⟩

open scoped Classical in
theorem Computes.maximum {A B Z : V m} {s : C.Term a} {t : C.Term b}
    (ms : Computes s v (liftV P A) p) (mt : Computes t v (liftV P B) p)
    (h : ∀ γ, if _ : mem (a γ) (b γ) then b γ = d γ else a γ = d γ)
    (z : Context.Term.MaxTest A B Z) :
    Computes (s.maximum t h) v (liftV P Z) p := by
  unfold Context.Term.maximum
  exact Computes.two (maximum_realizes P) _ ms mt z

theorem Realizes.ground_unique (r : Realizes check compute) {A B Z : V m} (h : f A B Z)
    (w : V m) : f A B w ↔ w = Z := by
  obtain ⟨p⟩ := ‹Nonempty P›
  exact ⟨fun g => liftV_inj (r.unique (r.ground_check g p) (r.ground_check h p)),
    fun e => e.symm ▸ h⟩

end Continuum.FiniteHeight.Values
end
