module

public import Continuum.ColumnSyntax
public import Continuum.ClubSyntax

/-! # One existential certificate for a full table reading -/

@[expose] public section
namespace Continuum.Language.Columns
open Hereditary Cardinal Table

variable {ρ : Cardinal.{0}} (h : ρ ≤ ℵ_ 2)

/-- R carries just the cells of the requested value. No absence of a
certificate for the opposite value is used in the test. -/
def Reading (j R : H) : Prop :=
  ∃ f, Checks.Bij f (Codec.carrier h) j ∧
    ∃ s : Set (Index ρ), IsClub s ∧ ∀ x, x ∉ s ∨ ∃ y,
      (Codec.ordinal h).relation (Codec.ordinal h) R x y ∧
      ∃ g, Checks.Column f j ((Codec.ordinal h).val x) ((Codec.ordinal h).val y) g

def Cells (P : Table ρ) (v : Bool) (R : H) : Prop :=
  ∀ x y, (Codec.ordinal h).relation (Codec.ordinal h) R x y ↔ P x y = some v

theorem cells_exist (P : Table ρ) (v : Bool) : ∃ R, Cells h P v R :=
  ((Codec.ordinal h).relation_onto (Codec.ordinal h) (fun x y => P x y = some v)).imp
    fun _ e x y => iff_of_eq (congrFun (congrFun e x) y)

theorem reading_iff {P : Table ρ} {v : Bool} {R : H} (a : Cells h P v R) (b : Address ρ) :
    Reading h (target h b).bound R ↔ P.Read b v := by
  constructor
  · rintro ⟨f,bj,s,club,ok⟩
    obtain ⟨e,he⟩ := ((Segment.whole h).bij_iff (target h b) f).mp bj
    refine ⟨e,s,club,?_⟩
    intro x hx
    obtain ⟨y,entry,cert⟩ := (ok x).resolve_left (not_not.mpr hx)
    rw [(correct h he x y).mp cert]
    exact (a x y).mp entry
  · rintro ⟨e,s,club,ok⟩
    obtain ⟨f,hf⟩ := (Segment.whole h).graph_exists (target h b) e
    refine ⟨f,((Segment.whole h).bij_iff _ f).mpr ⟨_,hf⟩,s,club,?_⟩
    intro x
    by_cases hx : x ∈ s
    · exact Or.inr ⟨_,(a _ _).mpr (ok x hx),(correct h hf _ _).mpr rfl⟩
    · exact Or.inl hx

universe u
variable {Γ : Type u} {C : Context Γ} {j r : Γ → H}

/-- The five local variables name the enumeration, club, row, column
and order-isomorphism graph, in that order. -/
noncomputable def reading (c : C.Ref (fun _ => Codec.carrier h))
    (addr : C.Ref j) (R : C.Ref r) : C.Code (fun γ => Reading h (j γ) (r γ)) := by
  let d := Codec.domain h c
  let e := (Codec.ordinal h).val
  let E := C.bind id
  let S := E.bind id
  let X := S.bind e
  let Y := X.bind e
  let f := C.last id
  let s := E.last id
  let x := S.last e
  let y := X.last e
  let g := Y.last id
  let t := (((addr.up id).up id).up e).up e
  let fx := ((f.up id).up e).up e
  let check := Context.any (((fx.up id).column (t.up id)
    ((x.up e).up id) (y.up id) g).code)
  let entry := ((((R.up id).up id).up e).up e).link (x.up e) y
  let found := (((d.up id).up id).up e).someOf (entry.code.and check)
  let visit := ((d.up id).up id).each
    ((x.inside (s.up e)).neg.code.or found)
  let onClub := Codec.someClub h (d.up id)
    (fun z U => ∀ i, i ∉ U ∨ ∃ k,
      (Codec.ordinal h).relation (Codec.ordinal h) (r z.1) i k ∧
      ∃ u, Checks.Column z.2 (j z.1) (e i) (e k) u) visit
  exact Context.any (((f.bij (c.up id) (addr.up id)).code).and onClub)

noncomputable def tableRead (c : C.Ref (fun _ => Codec.carrier h))
    (b : Γ → Address ρ) (addr : C.Ref (fun γ => (target h (b γ)).bound)) (R : C.Ref r)
    (P : Γ → Table ρ) (v : Γ → Bool) (hr : ∀ γ, Cells h (P γ) (v γ) (r γ)) :
    C.Code (fun γ => (P γ).Read (b γ) (v γ)) :=
  (reading h c addr R).congr fun γ => reading_iff h (hr γ) (b γ)

inductive Field where | domain | address | cells

def arguments (a b r : H) : Field → H
  | .domain => a
  | .address => b
  | .cells => r

noncomputable def inputs : Context (H × H) :=
  ⟨Field,fun z => arguments (Codec.carrier h) z.1 z.2⟩

noncomputable def program :
    (inputs h).Code (fun z => Reading h z.1 z.2) :=
  reading h ⟨Field.domain,fun _ => rfl⟩
    ⟨Field.address,fun _ => rfl⟩ ⟨Field.cells,fun _ => rfl⟩

/-- The same three-slot formula checks readings at both heights. It
contains no set parameters. The ordinal domain is an input variable. -/
noncomputable def formula : Existential Field := (program aleph12.le).formula

theorem formula_eq : formula = (program h).formula := rfl

theorem formula_iff {P : Table ρ} {v : Bool} {R : H} (a : Cells h P v R)
    (b : Address ρ) :
    formula.holds (arguments (Codec.carrier h) (target h b).bound R) ↔ P.Read b v := by
  rw [formula_eq h]
  exact ((program h).correct ((target h b).bound,R)).trans (reading_iff h a b)

end Continuum.Language.Columns
