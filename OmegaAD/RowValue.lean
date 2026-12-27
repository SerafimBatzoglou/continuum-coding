import OmegaAD.Data

/-! Boolean semantics of the finite row predicate. It sees the tested set A.
Its only auxiliary streams are explicit projections of A. -/
noncomputable section
namespace OmegaAD.Forcing
open Continuum Value Set
variable {P : Type} [Preorder P] {p q : P} {A : Name P} {e : Table} {on : Bool}

def bi (x y : Value P) : Value P := (xᶜ ⊔ y) ⊓ (yᶜ ⊔ x)

theorem bi_at {x y : Value P} :
    (bi x y).atCond p ↔ ∀ q ≤ p, (x.atCond q ↔ y.atCond q) := by
  simp only [bi,inf_at,imp_at]
  exact ⟨fun h r k => ⟨h.1 r k,h.2 r k⟩,fun h =>
    ⟨fun r k => (h r k).mp,fun r k => (h r k).mpr⟩⟩

def agree (A : Name P) (t : ℕ) (i a : I) : Value P :=
  ⨅ j : I, ⨅ _ : j < a, bi (Read coords A j) (data (fromRows A) t i j)

theorem agree_at (dec : Interprets (fromRows A) e p) (l : q ≤ p) (t : ℕ) (i a : I)
    (w : Bits) (he : ∀ j, field e t i j ↔ j ∈ w) :
    (agree A t i a).atCond q ↔ Initial (Read coords A) w a q := by
  simp only [agree,all_at,bi_at,Initial]
  constructor
  · exact fun h j u r k => (h j u r k).trans ((dec r (k.trans l) t i j).trans (he j))
  · exact fun h j u r k => (h j u r k).trans ((dec r (k.trans l) t i j).trans (he j)).symm

def totalRows (A : Name P) : Value P :=
  ⨅ a, ⨆ i, ⨆ t, A (coords.mark (a,i,t))

def control (A : Name P) : Value P :=
  ⨅ a, ⨅ i, ⨅ t, (A (coords.mark (a,i,t)))ᶜ ⊔
    (data (fromRows A) 0 i a ⊓ agree A 1 i a ⊓ bi (Read coords A a) (const P (t = true)))

def remainder (on : Bool) (A : Name P) : Value P :=
  ⨅ x, ⨅ _ : x ∉ range coords.mark,
    bi (A x) (const P (on = true) ⊓ (const P (x ∈ coords.zone) ⊓ agree A 2 x x))

def Rows (on : Bool) (A : Name P) : Value P :=
  totalRows A ⊓ (control A ⊓ remainder on A)

theorem rows_at (dec : Interprets (fromRows A) e p) :
    (Rows on A).atCond p ↔ Scan coords on e A p := by
  simp only [Rows,totalRows,control,remainder,inf_at,all_at,imp_at,bi_at]
  constructor
  · rintro ⟨h,g,d⟩
    constructor
    · intro q l a
      obtain ⟨r,k,i,m⟩ := (some_at ..).mp (h a) q l
      obtain ⟨s,f,t,y⟩ := (some_at ..).mp m r le_rfl
      exact ⟨s,f.trans k,i,t,y⟩
    · intro q l a i t y
      obtain ⟨⟨len,ag⟩,u⟩ := g a i t q l y
      exact ⟨(dec q l 0 i a).mp len,
        (agree_at dec l 1 i a (e.word i) (fun _ => Iff.rfl)).mp ag,u⟩
    · intro q l x m
      have E := d x m q l
      rw [agree_at dec l 2 x x (e.guess x) (fun _ => Iff.rfl)] at E
      exact E
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro a
      apply (some_at ..).mpr
      intro q l
      obtain ⟨r,k,i,t,u⟩ := h.total q l a
      exact ⟨r,k,i,(some_at ..).mpr fun s m => ⟨s,le_rfl,t,Value.down _ m u⟩⟩
    · intro a i t q l y
      obtain ⟨len,ag,u⟩ := h.control q l a i t y
      exact ⟨⟨(dec q l 0 i a).mpr len,
        (agree_at dec l 1 i a (e.word i) (fun _ => Iff.rfl)).mpr ag⟩,u⟩
    · intro x m q l
      rw [agree_at dec l 2 x x (e.guess x) (fun _ => Iff.rfl)]
      exact h.off q l x m

end OmegaAD.Forcing
