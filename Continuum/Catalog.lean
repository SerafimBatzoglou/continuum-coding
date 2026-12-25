module

public import Continuum.Lookup
public import Continuum.Segments

/-! # A one-parameter enumeration with a certified graph in both structures -/

@[expose] public section
namespace Continuum.FiniteHeight
open Language Template Cardinal

universe u
variable {m : ℕ} {X : Type u}

inductive Entry where
  | k | b | x

def entry {A : Type*} (k b x : A) : Entry → A
  | .k => k
  | .b => b
  | .x => x

/-- The graph condition in V ranges over arbitrary sets in both slots. -/
structure Catalog (m : ℕ) (X : Type u) extends Listing m X where
  encode : X ↪ V m
  formula : Existential Entry
  ambient : ∀ b x, formula.inV (entry (r m) b x) →
    ∃ i : Index m, (atIndex i).val.val = b ∧ (encode (atPos i)).val = x
  internal : ∀ i : Index m,
    formula.inClass (entry (top m) (atIndex i).val (encode (atPos i)))

namespace Catalog

theorem graph (C : Catalog m X) (b x : ZFSet.{0}) :
    C.formula.inV (entry (r m) b x) ↔
      ∃ i : Index m, (atIndex i).val.val = b ∧ (C.encode (C.atPos i)).val = x := by
  refine ⟨C.ambient b x,?_⟩
  rintro ⟨i,rfl,rfl⟩
  have h := C.formula.upward (closed m) _ (C.internal i)
  have eq : Subtype.val ∘ entry (top m) (atIndex i).val (C.encode (C.atPos i)) =
      entry (r m) (atIndex i).val.val (C.encode (C.atPos i)).val := by
    funext j
    cases j <;> rfl
  rwa [eq] at h

theorem local_graph (C : Catalog m X) (b x : V m) :
    C.formula.inClass (entry (top m) b x) ↔
      ∃ i : Index m, (atIndex i).val = b ∧ C.encode (C.atPos i) = x := by
  constructor
  · intro h
    have raw := C.formula.upward (closed m) _ h
    have eq : Subtype.val ∘ entry (top m) b x = entry (r m) b.val x.val := by
      funext j
      cases j <;> rfl
    rw [eq] at raw
    obtain ⟨i,hb,hx⟩ := C.ambient _ _ raw
    exact ⟨i,Subtype.ext hb,Subtype.ext hx⟩
  · rintro ⟨i,rfl,rfl⟩
    exact C.internal i

end Catalog

namespace Lookup
variable (F : Matrix (Params m))

abbrev PairSlots := Option Entry ⊕ Fin 2

def project : Existential Entry :=
  let k : PairSlots := .inl (some .k)
  let b : PairSlots := .inl (some .b)
  let x : PairSlots := .inl (some .x)
  let d : PairSlots := .inr 0
  let w : PairSlots := .inr 1
  ⟨Matrix.vec none ((formula F).check.rename (Matrix.add (params k b x d) w))⟩

theorem project_eval {W : Type 1} (R : W → W → Prop) (k b x bag : W) :
    (project F).check.eval R (Matrix.add (entry k b x) bag) ↔
      ∃ t : Fin 2 → W, (∀ j, R (t j) bag) ∧
        (formula F).check.eval R (Matrix.add (params k b x (t 0)) (t 1)) := by
  have eq (t : Fin 2 → W) :
      Sum.elim (Matrix.add (entry k b x) bag) t ∘
        Matrix.add (params (.inl (some .k)) (.inl (some .b)) (.inl (some .x))
          (.inr 0)) (.inr 1) = Matrix.add (params k b x (t 0)) (t 1) := by
    funext i
    rcases i with _ | (_|_|_|_) <;> rfl
  simp only [project,Matrix.eval_vec,Matrix.add_none,Matrix.eval_rename,eq]

theorem project_sound {b x : ZFSet.{0}} (h : (project F).inV (entry (r m) b x)) :
    ∃ B X D : V m, B.val = b ∧ X.val = x ∧ G F B X D := by
  obtain ⟨bag,h⟩ := h
  obtain ⟨t,_,ok⟩ := (project_eval F _ _ _ _ _).mp h
  obtain ⟨B,X,D,hb,hx,_,g⟩ := sound F (d := t 0) ⟨t 1,ok⟩
  exact ⟨B,X,D,hb,hx,g⟩

theorem project_complete {b x d : V m} (g : G F b x d) :
    (project F).inClass (entry (top m) b x) := by
  obtain ⟨w,hw⟩ := complete F g
  let t : Fin 2 → V m := ![d,w]
  obtain ⟨bag,h⟩ := collect t (mk_lt_aleph0.le.trans (aleph0_le_aleph _))
  exact ⟨bag,(project_eval F mem _ _ _ _).mpr ⟨t,fun i => (h _).mpr ⟨i,rfl⟩,hw⟩⟩

end Lookup

noncomputable def Template.Enumeration.catalog {F : Matrix (Params m)}
    (e : Enumeration F) : Catalog m (Set (Points m)) where
  toListing := e.listing
  encode := ⟨fun s => (asSet s).val,
    fun _ _ eq => (power m).symm.injective (Subtype.ext eq)⟩
  formula := Lookup.project F
  ambient := by
    intro b x h
    obtain ⟨B,X,D,rfl,rfl,g⟩ := Lookup.project_sound F h
    let i := ordinalIndex m ⟨B,(Classical.choose_spec g).1⟩
    have eq : (atIndex i).val = B :=
      congrArg Subtype.val ((ordinalIndex m).symm_apply_apply ⟨B,(Classical.choose_spec g).1⟩)
    have val := ((e.graph i X D).mp (eq.symm ▸ g)).1
    exact ⟨i,congrArg Subtype.val eq,congrArg Subtype.val val.symm⟩
  internal := fun i => Lookup.project_complete F ((e.graph i _ _).mpr ⟨rfl,rfl⟩)

end Continuum.FiniteHeight
