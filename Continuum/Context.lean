module

public import Continuum.Existential

/-!
# Compiling predicates on typed inputs

A context fixes the slots and their interpretations on external arguments.
Code is accompanied by its correctness theorem on all such arguments.
No elements of the interpretation occur in the compiled syntax.
-/

@[expose] public section
namespace Continuum.Language
open Hereditary

universe u v w
structure Context (Γ : Type u) where
  Slot : Type
  env : Γ → Slot → H

namespace Context
variable {Γ : Type u} {X : Type v} (C : Context Γ)

abbrev bind (e : X → H) : Context (Γ × X) where
  Slot := Option C.Slot
  env z := Matrix.add (C.env z.1) (e z.2)

structure Ref (a : Γ → H) where
  slot : C.Slot
  valid : ∀ γ, C.env γ slot = a γ

structure Code (p : Γ → Prop) where
  formula : Existential C.Slot
  correct : ∀ γ, formula.holds (C.env γ) ↔ p γ

structure Bounded (p : Γ → Prop) where
  formula : Matrix C.Slot
  correct : ∀ γ, formula.eval mem (C.env γ) ↔ p γ

variable {C} {a b d : Γ → H} {p q : Γ → Prop} {e : X → H}

def Ref.up (x : C.Ref a) (e : X → H) : (C.bind e).Ref (fun z => a z.1) :=
  ⟨some x.slot,fun z => x.valid z.1⟩

def last (C : Context Γ) (e : X → H) : (C.bind e).Ref (fun z => e z.2) :=
  ⟨none,fun _ => rfl⟩

def Bounded.code (f : C.Bounded p) : C.Code p :=
  ⟨.fromBounded f.formula,fun γ => (Existential.holds_fromBounded ..).trans (f.correct γ)⟩

def Bounded.neg (f : C.Bounded p) : C.Bounded (fun γ => ¬ p γ) :=
  ⟨f.formula.neg,fun γ => (Matrix.eval_neg ..).trans (not_congr (f.correct γ))⟩

def Bounded.and (f : C.Bounded p) (g : C.Bounded q) : C.Bounded (fun γ => p γ ∧ q γ) :=
  ⟨f.formula.and g.formula,fun γ =>
    (Matrix.eval_and ..).trans (and_congr (f.correct γ) (g.correct γ))⟩

def Bounded.imp (f : C.Bounded p) (g : C.Bounded q) : C.Bounded (fun γ => p γ → q γ) :=
  ⟨f.formula.imp g.formula,fun γ =>
    (Matrix.eval_imp ..).trans (imp_congr (f.correct γ) (g.correct γ))⟩

def Bounded.or (f : C.Bounded p) (g : C.Bounded q) : C.Bounded (fun γ => p γ ∨ q γ) :=
  ⟨f.formula.or g.formula,fun γ =>
    (Matrix.eval_or ..).trans (or_congr (f.correct γ) (g.correct γ))⟩

def Bounded.congr (f : C.Bounded p) (h : ∀ γ, p γ ↔ q γ) : C.Bounded q :=
  ⟨f.formula,fun γ => (f.correct γ).trans (h γ)⟩

def Code.congr (f : C.Code p) (h : ∀ γ, p γ ↔ q γ) : C.Code q :=
  ⟨f.formula,fun γ => (f.correct γ).trans (h γ)⟩

def Code.and (f : C.Code p) (g : C.Code q) : C.Code (fun γ => p γ ∧ q γ) :=
  ⟨f.formula.and g.formula,fun γ =>
    (Existential.holds_and ..).trans (and_congr (f.correct γ) (g.correct γ))⟩

def Code.or (f : C.Code p) (g : C.Code q) : C.Code (fun γ => p γ ∨ q γ) :=
  ⟨f.formula.or g.formula,fun γ =>
    (Existential.holds_or ..).trans (or_congr (f.correct γ) (g.correct γ))⟩

def Code.up (f : C.Code p) (e : X → H) : (C.bind e).Code (fun z => p z.1) :=
  ⟨f.formula.rename some,fun z => (Existential.holds_rename ..).trans (f.correct z.1)⟩

def Bounded.up (f : C.Bounded p) (e : X → H) : (C.bind e).Bounded (fun z => p z.1) :=
  ⟨f.formula.rename some,fun z => (Matrix.eval_rename ..).trans (f.correct z.1)⟩

def Ref.eq (x : C.Ref a) (y : C.Ref b) : C.Bounded (fun γ => a γ = b γ) :=
  ⟨.eq x.slot y.slot,fun γ => by simp [x.valid,y.valid]⟩

def Ref.inside (x : C.Ref a) (y : C.Ref b) : C.Bounded (fun γ => mem (a γ) (b γ)) :=
  ⟨.mem x.slot y.slot,fun γ => by simp [x.valid,y.valid]⟩

def Ref.subset (x : C.Ref a) (y : C.Ref b) :
    C.Bounded (fun γ => Checks.Subset mem (a γ) (b γ)) :=
  ⟨.subset x.slot y.slot,fun γ => by simp [x.valid,y.valid]⟩

def Ref.link (f : C.Ref d) (x : C.Ref a) (y : C.Ref b) :
    C.Bounded (fun γ => Checks.Link mem (d γ) (a γ) (b γ)) :=
  ⟨.link f.slot x.slot y.slot,fun γ => by simp [f.valid,x.valid,y.valid]⟩

def Ref.ord (x : C.Ref a) : C.Bounded (fun γ => Checks.Ord mem (a γ)) :=
  ⟨.ordinal x.slot,fun γ => by simp [x.valid]⟩

/-- e lists exactly the elements of the bounding set. The domain is
allowed to be empty. Neither decidability nor a chosen enumeration is needed. -/
structure Domain (C : Context Γ) (e : X → H) where
  carrier : H
  ref : C.Ref (fun _ => carrier)
  valid : ∀ y, mem y carrier ↔ ∃ x, e x = y

def Domain.up (s : C.Domain e) {Y : Type w} (d : Y → H) : (C.bind d).Domain e :=
  ⟨s.carrier,s.ref.up d,s.valid⟩

variable {p' : Γ × X → Prop}

def Domain.all (s : C.Domain e) (f : (C.bind e).Bounded p') :
    C.Bounded (fun γ => ∀ x, p' (γ,x)) := by
  refine ⟨.all s.ref.slot f.formula,fun γ => ?_⟩
  rw [Matrix.eval_all,s.ref.valid]
  constructor
  · exact fun h x => (f.correct _).mp (h _ ((s.valid _).mpr ⟨x,rfl⟩))
  · intro h y hy
    obtain ⟨x,rfl⟩ := (s.valid y).mp hy
    exact (f.correct (γ,x)).mpr (h x)

def Domain.ex (s : C.Domain e) (f : (C.bind e).Bounded p') :
    C.Bounded (fun γ => ∃ x, p' (γ,x)) := by
  refine ⟨.ex s.ref.slot f.formula,fun γ => ?_⟩
  rw [Matrix.eval_ex,s.ref.valid]
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨x,rfl⟩ := (s.valid y).mp hy
    exact ⟨x,(f.correct (γ,x)).mp h⟩
  · rintro ⟨x,h⟩
    exact ⟨e x,(s.valid _).mpr ⟨x,rfl⟩,(f.correct (γ,x)).mpr h⟩

def Domain.each (s : C.Domain e) (f : (C.bind e).Code p') :
    C.Code (fun γ => ∀ x, p' (γ,x)) := by
  refine ⟨.all s.ref.slot f.formula,fun γ => ?_⟩
  rw [Existential.holds_all,s.ref.valid]
  constructor
  · exact fun h x => (f.correct _).mp (h _ ((s.valid _).mpr ⟨x,rfl⟩))
  · intro h y hy
    obtain ⟨x,rfl⟩ := (s.valid y).mp hy
    exact (f.correct (γ,x)).mpr (h x)

/-- Compile a typed existential with a positive guard for the range
of its encoding. Correctness is only needed on valid inputs. -/
def existsOf (guard : (C.bind (id : H → H)).Code (fun z => ∃ x, e x = z.2))
    (f : (C.bind e).Code p') : C.Code (fun γ => ∃ x, p' (γ,x)) := by
  refine ⟨.ex (.and guard.formula f.formula),fun γ => ?_⟩
  rw [Existential.holds_ex]
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨g,u⟩ := (Existential.holds_and ..).mp h
    obtain ⟨x,rfl⟩ := (guard.correct (γ,y)).mp g
    exact ⟨x,(f.correct (γ,x)).mp u⟩
  · rintro ⟨x,h⟩
    exact ⟨e x,(Existential.holds_and ..).mpr
      ⟨(guard.correct (γ,e x)).mpr ⟨x,rfl⟩,(f.correct (γ,x)).mpr h⟩⟩

def Domain.someOf (s : C.Domain e) (f : (C.bind e).Code p') :
    C.Code (fun γ => ∃ x, p' (γ,x)) :=
  existsOf (((C.last id).inside (s.ref.up id)).code.congr (fun z => s.valid z.2)) f

def any {p : Γ × H → Prop} (f : (C.bind id).Code p) :
    C.Code (fun γ => ∃ y, p (γ,y)) := by
  refine ⟨.ex f.formula,fun γ => ?_⟩
  rw [Existential.holds_ex]
  exact exists_congr fun y => f.correct (γ,y)

/-- An existential quantifier over a type covered by a total decoding
map. Irrelevant data in the witness are invisible to the check. -/
def cover {p : Γ → X → Prop} (d : H → X) (onto : Function.Surjective d)
    (f : (C.bind id).Code (fun z => p z.1 (d z.2))) :
    C.Code (fun γ => ∃ x, p γ x) :=
  (any f).congr fun γ => by
    constructor
    · exact fun ⟨y,h⟩ => ⟨d y,h⟩
    · rintro ⟨x,h⟩
      obtain ⟨y,rfl⟩ := onto x
      exact ⟨y,h⟩

end Context
end Continuum.Language
