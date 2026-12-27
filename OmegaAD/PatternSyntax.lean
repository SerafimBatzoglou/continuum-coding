import OmegaAD.CodeSyntax

/-! From the tree clauses to a single universal formula. The only variable
ranges besides arbitrary universally quantified sets are members of sets. -/
noncomputable section
namespace OmegaAD.Logic
open Continuum Value Forcing Pattern
variable {P : Type} [Preorder P] {p : P}

abbrev Trees := ∀ {P : Type} [Preorder P], Forcing.Name P → Forcing.Name P → Value P

def verify (T : Trees) : Clause :=
  fun C b => b.lawsᶜ ⊔ (mask C ⊓ (codes C ⊓ T C b.Y))

def valid (T : Trees) (C : Forcing.Name P) : Value P :=
  mask C ⊓ (codes C ⊓ ⨅ Y, T C Y)

theorem verify_eq (T : Trees) (C : Forcing.Name P) :
    applyClause (verify T) C = valid T C := by
  apply Value.ext
  intro p
  simp only [valid,applyClause,verify,all_at,inf_at,imp_at]
  constructor
  · intro h
    have d (Y : Forcing.Name P) := h (Pack.canonical Y) p le_rfl
      (by rw [Pack.valid]; trivial)
    exact ⟨(d C).1,(d C).2.1,fun Y => (d Y).2.2⟩
  · exact fun h b q k _ => ⟨Value.down _ k h.1,Value.down _ k h.2.1,Value.down _ k (h.2.2 b.Y)⟩

abbrev SyntaxFor (T : Trees) :=
  Test arithmetic initial (fun w _ => T (fromRows w.A) w.Y)

def combine {T : Trees} (d : SyntaxFor T) : Certificate (verify T) :=
  ⟨((maskT initial).and ((codesT initial).and d)).arith⟩

def definition {T : Trees} (d : SyntaxFor T) (on : Bool) := (combine d).formula on

theorem literal {T : Trees} (d : SyntaxFor T) (on : Bool) (X : Literal.V) :
    (definition d on).holds height.toZFSet X ↔
      Language.Checks.Subset Language.belongs X height.toZFSet ∧
        (familyValue (valid T) on (Literal.trace X)).atCond () := by
  rw [definition,Certificate.literal]
  rw [show applyClause (P := Unit) (verify T) = valid T from funext (verify_eq T)]

theorem boolean [Nonempty P] {T : Trees} (d : SyntaxFor T) (on : Bool) (A : Forcing.Name P) :
    (definition d on).truth (SmallName.ground P height) ((Boolean.pts P).write A) =
      familyValue (valid T) on A := by
  rw [definition,Certificate.boolean]
  rw [show applyClause (P := P) (verify T) = valid T from funext (verify_eq T)]

theorem old {T : Trees} {B : Bits} {e : Table}
    (h : ∀ a b c d, Four a b c d → (index4 a b c d ∈ B ↔ Q (source e) a b c d))
    (m : ∀ a n i, indexU a n i ∈ B ↔ orders.f a n = i)
    (ok : ∀ Y, T (Forcing.check P B) Y = ⊤) :
    valid T (Forcing.check P B) = ⊤ := by
  rw [valid,check_mask h,check_codes h m]
  simp only [ok,iInf_top,inf_top_eq]

theorem target {T : Trees} {C : Forcing.Name P} (h : (valid T C).atCond p) :
    Coded p (column C) slot ∧ ReadsColumn C (column C) p ∧
      (∀ q ≤ p, Rule (column C q)) ∧ ∀ Y, (T C Y).atCond p :=
  ⟨codes_at h.2.1,reads _ _,fun _ k => rule (Value.down _ k h.1),(all_at ..).mp h.2.2⟩

end OmegaAD.Logic
