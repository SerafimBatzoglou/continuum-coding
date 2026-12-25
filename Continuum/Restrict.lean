module

public import Continuum.Pointed

/-!
# Restriction of a certified graph to H and composition

The composition is evaluated on arbitrary sets in V. A single transitive
cover around the inputs and the entire certificate ensures soundness.
-/

@[expose] public section
namespace Continuum.FiniteHeight
open Cardinal Language Template

namespace Entry

abbrev CoverSlots := Option Entry ⊕ Fin 3

def restrict (p : Existential Entry) : Existential Entry :=
  let a : Entry → CoverSlots := fun i => .inl (some i)
  let w : CoverSlots := .inr 0
  let z : CoverSlots := .inr 1
  let f : CoverSlots := .inr 2
  ⟨Matrix.vec none ((Matrix.trans z).and ((Matrix.inj z (a .k) f).and
    ((Matrix.mem (a .b) z).and ((Matrix.mem (a .x) z).and ((Matrix.mem w z).and
      (p.check.rename (Matrix.add a w)))))))⟩

variable {m : ℕ} {W : Type 1} (p q : Existential Entry)

theorem restrict_eval (R : W → W → Prop) (k b x bag : W) :
    (restrict p).check.eval R (Matrix.add (entry k b x) bag) ↔
      ∃ t : Fin 3 → W, (∀ i, R (t i) bag) ∧ Checks.Trans R (t 1) ∧
        Checks.Inj R (t 1) k (t 2) ∧ R b (t 1) ∧ R x (t 1) ∧ R (t 0) (t 1) ∧
        p.check.eval R (Matrix.add (entry k b x) (t 0)) := by
  have eq (t : Fin 3 → W) : Sum.elim (Matrix.add (entry k b x) bag) t ∘
      Matrix.add (fun i => .inl (some i)) (.inr 0) = Matrix.add (entry k b x) (t 0) := by
    funext i
    cases i <;> rfl
  simp only [restrict,Matrix.eval_vec,Matrix.eval_and,Matrix.eval_trans,Matrix.eval_inj,
    Matrix.eval_mem,Matrix.eval_rename,eq]
  rfl

theorem restrict_sound {b x : ZFSet.{0}} (h : (restrict p).inV (entry (r m) b x)) :
    ∃ B X : V m, B.val = b ∧ X.val = x ∧ p.inClass (entry (top m) B X) := by
  obtain ⟨bag,h⟩ := h
  obtain ⟨t,_,tr,inj,hb,hx,hw,yes⟩ := (restrict_eval p _ _ _ _ _).mp h
  have size := Existential.size_of_inj inj
  unfold r at size
  rw [Ordinal.card_toZFSet,Cardinal.card_ord] at size
  have incl y (hy : y ∈ t 1) : In m y := Height.inside tr size y (tr y hy)
  let B : V m := ⟨b,incl _ hb⟩
  let X : V m := ⟨x,incl _ hx⟩
  have e : Subtype.val ∘ entry (top m) B X = entry (r m) b x := by
    funext i
    cases i <;> rfl
  refine ⟨B,X,rfl,rfl,(p.inClass_iff (closed m) _).mpr ⟨_,incl _ hw,?_⟩⟩
  rwa [e]

theorem restrict_complete {b x : V m} (h : p.inClass (entry (top m) b x)) :
    (restrict p).inClass (entry (top m) b x) := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨z,f,tr,inj,g⟩ := Lookup.wrap (m := m) ![b,x,w]
  let t : Fin 3 → V m := ![w,z,f]
  obtain ⟨bag,hb⟩ := collect t (mk_lt_aleph0.le.trans (aleph0_le_aleph _))
  exact ⟨bag,(restrict_eval p mem _ _ _ _).mpr
    ⟨t,fun i => (hb _).mpr ⟨i,rfl⟩,tr,inj,g 0,g 1,g 2,hw⟩⟩

def comp : Existential Entry :=
  let a : Entry → CoverSlots := fun i => .inl (some i)
  let y : CoverSlots := .inr 0
  let w : CoverSlots := .inr 1
  let u : CoverSlots := .inr 2
  ⟨Matrix.vec none ((Prefix.atRow p (a .k) (a .b) y w).and
    (Prefix.atRow q (a .k) y (a .x) u))⟩

theorem comp_eval (R : W → W → Prop) (k b x bag : W) :
    (comp p q).check.eval R (Matrix.add (entry k b x) bag) ↔
      ∃ t : Fin 3 → W, (∀ i, R (t i) bag) ∧
        p.check.eval R (Matrix.add (entry k b (t 0)) (t 1)) ∧
        q.check.eval R (Matrix.add (entry k (t 0) x) (t 2)) := by
  simp only [comp,Matrix.eval_vec,Matrix.eval_and,Prefix.atRow_eval]
  rfl

theorem comp_iff (k b x : V m) :
    (comp p q).inClass (entry k b x) ↔
      ∃ y, p.inClass (entry k b y) ∧ q.inClass (entry k y x) := by
  constructor
  · rintro ⟨bag,h⟩
    obtain ⟨t,_,h,g⟩ := (comp_eval p q mem _ _ _ _).mp h
    exact ⟨t 0,⟨t 1,h⟩,⟨t 2,g⟩⟩
  · rintro ⟨y,⟨w,h⟩,⟨u,g⟩⟩
    let t : Fin 3 → V m := ![y,w,u]
    obtain ⟨bag,hb⟩ := collect t (mk_lt_aleph0.le.trans (aleph0_le_aleph _))
    exact ⟨bag,(comp_eval p q mem _ _ _ _).mpr ⟨t,fun i => (hb _).mpr ⟨i,rfl⟩,h,g⟩⟩

end Entry

namespace Pointed
variable {m : ℕ} {F : Matrix (Params m)} (e : Enumeration F)

def Accurate (m : ℕ) (q : Existential Entry) :=
  ∀ (s : Set (Points m)) (x : V m),
    q.inClass (entry (top m) (asSet s).val x) ↔ value s = x

def composite (F : Matrix (Params m)) (q : Existential Entry) :=
  Entry.restrict (Entry.comp (Lookup.project F) q)

noncomputable def catalog (q : Existential Entry) (ok : Accurate m q) : Catalog m (V m) where
  toListing := listing e
  encode := Function.Embedding.refl _
  formula := composite F q
  ambient := by
    intro b x h
    obtain ⟨B,X,rfl,rfl,g⟩ := Entry.restrict_sound _ h
    obtain ⟨Y,p,t⟩ := (Entry.comp_iff _ _ _ _ _).mp g
    obtain ⟨i,rfl,rfl⟩ := (e.catalog.local_graph _ _).mp p
    exact ⟨i,rfl,congrArg Subtype.val ((ok (e.values i) X).mp t)⟩
  internal := by
    intro i
    apply Entry.restrict_complete
    exact (Entry.comp_iff _ _ _ _ _).mpr
      ⟨_,e.catalog.internal i,(ok (e.values i) _).mpr rfl⟩

end Pointed
end Continuum.FiniteHeight
