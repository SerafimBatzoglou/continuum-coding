module

public import Continuum.HeightImages

/-! # Existential witnesses encoded by a pair of binary relations -/

@[expose] public section
namespace Continuum.FiniteHeight
open Language
variable {height : ℕ}

namespace Context
universe u v w
variable {Γ : Type u} {X : Type v} {Y : Type w} {C : Context height Γ}

/-- The represented object and its two codes are available while verifying
the semantics. Only the two set variables are visible to the formula. -/
structure Witness (R : V height → V height → X → Prop) where
  a : V height
  b : V height
  x : X
  valid : R a b x

abbrev extend (C : Context height Γ) (R : V height → V height → X → Prop) : Context height (Γ × Witness R) where
  Slot := Option (Option C.Slot)
  env z := Matrix.add (Matrix.add (C.env z.1) z.2.a) z.2.b

variable {a : Γ → V height} {R : V height → V height → X → Prop}

def Ref.extend (f : C.Ref a) (R : V height → V height → X → Prop) :
    (C.extend R).Ref (fun z => a z.1) :=
  ⟨some (some f.slot),fun z => f.valid z.1⟩

def first (C : Context height Γ) (R : V height → V height → X → Prop) :
    (C.extend R).Ref (fun z => z.2.a) := ⟨some none,fun _ => rfl⟩

def second (C : Context height Γ) (R : V height → V height → X → Prop) :
    (C.extend R).Ref (fun z => z.2.b) := ⟨none,fun _ => rfl⟩

def two (R : V height → V height → X → Prop) (total : ∀ x, ∃ a b, R a b x)
    (test : ((C.bind id).bind id).Code (fun z => ∃ x, R z.1.2 z.2 x))
    (p : Γ → X → Prop)
    (body : (C.extend R).Code (fun z => p z.1 z.2.x)) :
    C.Code (fun γ => ∃ x, p γ x) := by
  refine ⟨.ex (.ex (.and test.formula body.formula)),fun γ => ?_⟩
  simp only [Existential.holdsAt_ex,Existential.holdsAt_and]
  constructor
  · rintro ⟨a,b,h,g⟩
    obtain ⟨x,hx⟩ := (test.correct ((γ,a),b)).mp h
    exact ⟨x,(body.correct (γ,⟨a,b,x,hx⟩)).mp g⟩
  · rintro ⟨x,hx⟩
    obtain ⟨a,b,h⟩ := total x
    exact ⟨a,b,(test.correct ((γ,a),b)).mpr ⟨x,h⟩,(body.correct (γ,⟨a,b,x,h⟩)).mpr hx⟩

def boolAll {p : Γ → Bool → Prop} (f : ∀ b, C.Code (fun γ => p γ b)) :
    C.Code (fun γ => ∀ b, p γ b) :=
  ((f false).and (f true)).congr fun _ =>
    ⟨fun ⟨l,r⟩ b => by cases b <;> assumption,fun h => ⟨h _,h _⟩⟩

def threeAll {p : Γ → Fin 3 → Prop} (f : ∀ i, C.Code (fun γ => p γ i)) :
    C.Code (fun γ => ∀ i, p γ i) :=
  ((f 0).and ((f 1).and (f 2))).congr fun _ => by
    constructor
    · rintro ⟨l,m,r⟩ ⟨i,hi⟩
      match i with
      | 0 => exact l
      | 1 => exact m
      | 2 => exact r
      | n+3 => omega
    · exact fun h => ⟨h _,h _,h _⟩

def byBit {v : Γ → Bool} {p : Γ → Bool → Prop}
    (test : C.Bounded (fun γ => v γ = true)) (f : ∀ b, C.Code (fun γ => p γ b)) :
    C.Code (fun γ => p γ (v γ)) :=
  ((test.code.and (f true)).or (test.neg.code.and (f false))).congr fun γ => by
    cases v γ <;> simp

end Context
end Continuum.FiniteHeight
