module

public import Continuum.PointedBad

/-! # The existential graph of the total pointed-relation decoding -/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Pointed
open Cardinal Language Template
variable {m : ℕ} {Γ : Type 1} {C : Context m Γ}
variable {a b d : Γ → V m}

def isEmpty (x : C.Ref a) : C.Code (fun γ => (a γ).val = ∅) := by
  let y := C.last id
  refine (x.bex (y.eq y)).neg.code.congr ?_
  intro γ
  rw [← empty_iff,Empty]
  simp only [and_true]

def decoder (k : C.Ref (fun _ => top m)) (s : C.Ref a) (x : C.Ref b) :
    C.Code (fun γ => value (view (a γ)) = b γ) := by
  let r := C.last id
  let t := k.up id
  let side := (validCode t r (x.up id)).or ((badCode t r).and (isEmpty (x.up id)))
  refine (Context.any ((named t r (s.up id)).and side)).congr ?_
  intro γ
  rw [← output_iff,Output]
  change (∃ r, Q r = relation (view (a γ)) ∧
    (Valid r (b γ) ∨ (Bad (Q r) ∧ (b γ).val = ∅))) ↔ _
  simp only [valid_iff]
  constructor
  · rintro ⟨r,eq,h⟩
    rwa [eq] at h
  · intro h
    obtain ⟨r,eq⟩ := Q_onto (relation (view (a γ)))
    exact ⟨r,eq,by rwa [eq]⟩

def inputs (m : ℕ) : Context m (V m × V m) :=
  ⟨Entry,fun z => entry (top m) z.1 z.2⟩

def check (m : ℕ) : (inputs m).Code (fun z => value (view z.1) = z.2) :=
  decoder (C := inputs m) (a := Prod.fst) (b := Prod.snd)
    ⟨.k,fun _ => rfl⟩ ⟨.b,fun _ => rfl⟩ ⟨.x,fun _ => rfl⟩

def formula (m : ℕ) : Existential Entry := (check m).formula

theorem accurate (m : ℕ) : Accurate m (formula m) := by
  intro s x
  have h := (check m).correct ((asSet s).val,x)
  change _ ↔ value (view (asSet s).val) = x at h
  rw [view_asSet] at h
  exact h

end Continuum.FiniteHeight.Pointed
end
