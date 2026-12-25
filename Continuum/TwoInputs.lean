import Continuum.ImageNames

/-! # Ground calculations by two-input operations on small sets -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName
open Cardinal Value Language bSet Internal
open Language.Matrix (add)

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α β : Type} {p : P}
namespace Compiled
open Hereditary BooleanTest.Game
variable {Γ : Type 1} {C : Context Γ}
    {a b d : Γ → H} {v : C.Slot → Obj P} {q : P} {x y : Obj P}

abbrev Operation (f : H → H → H → Prop) :=
  ∀ {Δ : Type 1} {D : Context Δ} {a b d : Δ → H}, D.Ref a → D.Ref b → D.Ref d →
    D.Code (fun γ => f (a γ) (b γ) (d γ))

structure Realizes {f : H → H → H → Prop} (check : Operation f)
    (compute : Obj P → Obj P → Obj P → Value P) : Prop where
  eval : ∀ {Δ : Type 1} {D : Context Δ} {a b d : Δ → H}
    (A : D.Ref a) (B : D.Ref b) (Z : D.Ref d) (v : D.Slot → Obj P),
    val v (check A B Z).formula = compute (v A.slot) (v B.slot) (v Z.slot)
  unique : ∀ {x y z w : Obj P} {p : P},
    (compute x y z).atCond p → (compute x y w).atCond p → (z =ᴮ w).atCond p

variable {f : H → H → H → Prop} {check : Operation f} {compute : Obj P → Obj P → Obj P → Value P}

abbrev tripleCtx : Context (H × H × H) :=
  ⟨Option Bool,fun z i => i.elim z.2.2 (fun b => if b then z.2.1 else z.1)⟩

theorem Realizes.ground_check (r : Realizes check compute) {A B Z : H} (h : f A B Z)
    (p : P) : (compute (liftH P A) (liftH P B) (liftH P Z)).atCond p := by
  let i : tripleCtx.Ref Prod.fst := ⟨some false,fun _ => rfl⟩
  let j : tripleCtx.Ref (fun z => z.2.1) := ⟨some true,fun _ => rfl⟩
  let k : tripleCtx.Ref (fun z => z.2.2) := ⟨none,fun _ => rfl⟩
  have t := cert_ground _ _ (((check i j k).correct (A,B,Z)).mpr h) p
  rw [r.eval i j k] at t
  exact t

theorem Computes.two (r : Realizes check compute)
    (valid : ∀ γ z, f (a γ) (b γ) z ↔ z = d γ)
    {A B Z : H} {s : C.Term a} {t : C.Term b}
    (m : Computes s v (liftH P A) p) (n : Computes t v (liftH P B) p)
    (h : f A B Z) : Computes (s.computeTwo t f check valid) v (liftH P Z) p := by
  refine ⟨liftH_packed _,fun z q l => ?_⟩
  let a' := fun z : Γ × H => a z.1
  let b' := fun z : Γ × H => b z.1
  let A' := ((C.bind id).known a').keep b'
  let B' := ((C.bind id).given a').known b'
  let Z' := ((C.last id).keep a').keep b'
  let w := fun x : Obj P => add (add (add v x) (liftH P A)) (liftH P B)
  simp only [Context.Term.computeTwo]
  rw [((m.down l).up id z.val).use,(((n.down l).up id z.val).keep a' (liftH P A)).use]
  change (val (w z.val) (check A' B' Z').formula).atCond q ↔ _
  have g := r.ground_check h q
  constructor
  · rw [r.eval A' B' Z']
    exact fun u => r.unique u g
  · intro e
    have t : (val (w (liftH P Z)) (check A' B' Z').formula).atCond q := by
      rw [r.eval A' B' Z']; exact g
    refine cert_subst _ t ?_
    rintro (_|(_|(_|i)))
    · exact eq_refl _ _
    · exact eq_refl _ _
    · exact eq_flip e
    · exact eq_refl _ _

def rectangle (A B Z : Obj P) :=
  (⨅ z : Obj P, z ∈ᴮ Z ⟹ ⨆ x : Obj P, x ∈ᴮ A ⊓ ⨆ y : Obj P, y ∈ᴮ B ⊓ z =ᴮ bSet.pair x y) ⊓
  (⨅ x : Obj P, x ∈ᴮ A ⟹ ⨅ y : Obj P, y ∈ᴮ B ⟹ bSet.pair x y ∈ᴮ Z)

theorem rectangle_inclusion {A B Z W z : Obj P} (m : (rectangle A B Z).atCond p)
    (n : (rectangle A B W).atCond p) (l : q ≤ p) (h : (z ∈ᴮ Z).atCond q) :
    (z ∈ᴮ W).atCond q := by
  have a := (imp_at ..).mp ((all_at ..).mp m.1 z) q l h
  apply Value.regular
  intro u d
  obtain ⟨r,k,x,b,g⟩ := (some_at ..).mp a u d
  obtain ⟨s,j,y,c,e⟩ := (some_at ..).mp g r le_rfl
  have y' := (imp_at ..).mp ((all_at ..).mp n.2 x) r (k.trans (d.trans l)) b
  exact ⟨s,j.trans k,mem_subst (eq_flip e) (eq_refl _ _)
    ((imp_at ..).mp ((all_at ..).mp y' y) s j c)⟩

theorem product_realizes (P : Type) [Preorder P] [Nonempty P] :
    Realizes (f := Context.Term.Product) Context.Term.productCheck (rectangle (P := P)) where
  eval := by
    intro Δ D a b d A B Z v
    simp only [val,Context.Term.productCheck,Context.Bounded.code,cert_fromBounded _ (aleph0_le_aleph _),
      Context.Ref.bex,Context.Bounded.and,Context.Ref.ball,Context.Ref.pair,Context.Ref.up,
      Context.last,truth_exists,truth_pair,truth,Language.Matrix.add_none,Language.Matrix.add_some,
      exists_equal,rectangle]
  unique := by
    intro A B Z W p m n
    exact (Internal.eq_iff ..).mpr fun _ _ l => ⟨rectangle_inclusion m n l,rectangle_inclusion n m l⟩

def tag (A Z : Obj P) (n : ℕ) :=
  ⨆ x : Obj P, x ∈ᴮ A ⊓ Z =ᴮ bSet.pair (ground P n) x

def tagged (A Z : Obj P) (n : ℕ) :=
  ⨅ x : Obj P, x ∈ᴮ A ⟹ bSet.pair (ground P n) x ∈ᴮ Z

def sumSet (A B Z : Obj P) :=
  (⨅ z : Obj P, z ∈ᴮ Z ⟹ (tag A z 0 ⊔ tag B z 1)) ⊓ (tagged A Z 0 ⊓ tagged B Z 1)

theorem tag_mem {A z W : Obj P} {n : ℕ} (e : (tagged A W n).atCond p)
    (l : q ≤ p) (h : (tag A z n).atCond q) : (z ∈ᴮ W).atCond q := by
  apply Value.regular
  intro u d
  obtain ⟨r,k,x,m,g⟩ := (some_at ..).mp h u d
  exact ⟨r,k,mem_subst (eq_flip g) (eq_refl _ _)
    ((imp_at ..).mp ((all_at ..).mp e x) r (k.trans (d.trans l)) m)⟩

theorem sum_inclusion {A B Z W z : Obj P} (m : (sumSet A B Z).atCond p)
    (n : (sumSet A B W).atCond p) (l : q ≤ p) (h : (z ∈ᴮ Z).atCond q) :
    (z ∈ᴮ W).atCond q := by
  have a := (imp_at ..).mp ((all_at ..).mp m.1 z) q l h
  apply Value.regular
  intro u d
  obtain ⟨r,k,g|g⟩ := a u d
  · exact ⟨r,k,tag_mem n.2.1 (k.trans (d.trans l)) g⟩
  · exact ⟨r,k,tag_mem n.2.2 (k.trans (d.trans l)) g⟩

theorem sum_realizes (P : Type) [Preorder P] [Nonempty P] :
    Realizes (f := fun x y => Tagged.SumTest x y (nat 0) (nat 1)) Tagged.check (sumSet (P := P)) where
  eval := by
    intro Δ D a b d A B Z v
    apply Value.ext
    intro p
    simp only [Tagged.check]
    rw [(numeral_value v 0 p).use,
      (numeral_value (C := D.given (fun _ => nat 0)) (add v (ground P (0 : ℕ))) 1 p).use]
    simp only [val,Tagged.raw,Context.Bounded.code,cert_fromBounded _ (aleph0_le_aleph _),
      Context.Ref.bex,Context.Bounded.and,Context.Bounded.or,Context.Ref.ball,Context.Ref.pair,
      Context.Ref.up,Context.Ref.keep,Context.known,Context.last,truth_exists,truth_pair,truth_or,
      truth,Language.Matrix.add_none,Language.Matrix.add_some,exists_equal,sumSet,tagged,tag]
  unique := by
    intro A B Z W p m n
    exact (Internal.eq_iff ..).mpr fun _ _ l => ⟨sum_inclusion m n l,sum_inclusion n m l⟩

end Compiled

end Continuum.SmallName
end
