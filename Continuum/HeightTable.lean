module

public import Continuum.HeightReading

/-! # Certificates for partial tables and readings of either value -/

@[expose] public section
namespace Continuum.FiniteHeight
open Language Cardinal
variable {height : ℕ}

namespace Tables
variable {ρ : Cardinal.{0}} (h : ρ ≤ base height)

def Rep (a b : V height) (P : Table ρ) := Columns.Cells h P false a ∧ Columns.Cells h P true b

theorem total (P : Table ρ) : ∃ a b, Rep h a b P := by
  obtain ⟨a,ha⟩ := Columns.cells_exist h P false
  obtain ⟨b,hb⟩ := Columns.cells_exist h P true
  exact ⟨a,b,ha,hb⟩

theorem valid (a b : V height) :
    (∀ x y, ¬ ((Codec.ordinal h).relation (Codec.ordinal h) a x y ∧
      (Codec.ordinal h).relation (Codec.ordinal h) b x y)) ↔ ∃ P, Rep h a b P := by
  classical
  let R := (Codec.ordinal h).relation (Codec.ordinal h)
  constructor
  · intro disj
    let P : Table ρ := fun x y =>
      if R a x y then some false else if R b x y then some true else none
    refine ⟨P,?_,?_⟩
    · intro x y
      change R a x y ↔ _
      by_cases u : R a x y <;> by_cases v : R b x y <;> simp [P,u,v]
    · intro x y
      change R b x y ↔ _
      by_cases u : R a x y
      · have v : ¬ R b x y := fun k => disj _ _ ⟨u,k⟩
        simp [P,u,v]
      · by_cases v : R b x y <;> simp [P,u,v]
  · rintro ⟨P,l,r⟩ x y ⟨h₁,h₂⟩
    exact Bool.false_ne_true (Option.some.inj (((l x y).mp h₁).symm.trans ((r x y).mp h₂)))

universe u v w
variable {Γ : Type u} {X : Type v} {Y : Type w} {C : Context height Γ}
variable {a b : Γ → V height}

noncomputable def check (c : C.Ref (fun _ => Codec.carrier h)) (A : C.Ref a) (B : C.Ref b) :
    C.Bounded (fun γ => ∃ P, Rep h (a γ) (b γ) P) := by
  let e := (Codec.ordinal h).val
  let d := Codec.domain h c
  let x := (C.last e).up e
  let y := (C.bind e).last e
  let left := ((A.up e).up e).link x y
  let right := ((B.up e).up e).link x y
  exact (d.all ((d.up e).all (left.and right).neg)).congr fun γ => valid h (a γ) (b γ)

noncomputable def someTable (c : C.Ref (fun _ => Codec.carrier h))
    (p : Γ → Table ρ → Prop) (f : (C.extend (Rep h)).Code (fun z => p z.1 z.2.x)) :
    C.Code (fun γ => ∃ P, p γ P) :=
  Context.two _ (total h) (check h ((c.up id).up id)
    ((C.last id).up id) ((C.bind id).last id)).code p f

structure Named (C : Context height Γ) (P : Γ → Table ρ) where
  graph : Bool → Γ → V height
  ref : ∀ v, C.Ref (graph v)
  correct : ∀ v γ, Columns.Cells h (P γ) v (graph v γ)

namespace Named
variable {h} {P : Γ → Table ρ}

def fresh (C : Context height Γ) (h : ρ ≤ base height) :
    Named h (C.extend (Rep h)) (fun z => z.2.x) where
  graph v z := if v then z.2.b else z.2.a
  ref v := by
    cases v
    · exact C.first _
    · exact C.second _
  correct v z := by
    cases v
    · exact z.2.valid.1
    · exact z.2.valid.2

def up (t : Named h C P) (e : X → V height) : Named h (C.bind e) (fun z => P z.1) :=
  ⟨fun v z => t.graph v z.1,fun v => (t.ref v).up e,fun v z => t.correct v z.1⟩

def extend (t : Named h C P) (R : V height → V height → X → Prop) :
    Named h (C.extend R) (fun z => P z.1) :=
  ⟨fun v z => t.graph v z.1,fun v => (t.ref v).extend R,fun v z => t.correct v z.1⟩

noncomputable def cell (t : Named h C P) (s : Bool) {x y : Γ → Continuum.Index ρ}
    (u : C.Ref (fun γ => (Codec.ordinal h).val (x γ)))
    (v : C.Ref (fun γ => (Codec.ordinal h).val (y γ))) :
    C.Bounded (fun γ => P γ (x γ) (y γ) = some s) :=
  ((t.ref s).link u v).congr fun γ => t.correct s γ _ _

noncomputable def read (t : Named h C P) (s : Bool)
    (c : C.Ref (fun _ => Codec.carrier h)) (b : Γ → Table.Address ρ)
    (addr : C.Ref (fun γ => (Columns.target h (b γ)).bound)) :
    C.Code (fun γ => (P γ).Read (b γ) s) :=
  Columns.tableRead h c b addr (t.ref s) P (fun _ => s) (t.correct s)

end Named
end Tables
end Continuum.FiniteHeight
