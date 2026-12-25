import Continuum.RelativeKnaster
import Continuum.ChainSets

/-! # The finite label order with arbitrary names for the label bits -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName Limits
open BooleanTest.Game (pick_at left_at right_at)

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

abbrev FinitePart (V : Type) := Q (fun _ : Set V => (∅ : RealCode))
abbrev LabelsAt (P : Type) [Preorder P] (V : Type) := Set V → ℕ → Value P
variable {L : LabelsAt P V}

def retype {l : Set V → RealCode} (k : Set V → RealCode) (x : Q l) : Q k :=
  ⟨x.supp,x.finite,x.len,x.bit,x.inside⟩

def known (L : LabelsAt P V) (p : P) (u : Set V) : RealCode :=
  {n | (L u n).atCond p}

theorem retype_mono {a b : Set V → RealCode} (sub : ∀ u, a u ⊆ b u)
    {x y : Q a} (h : x ≤ y) : retype b x ≤ retype b y :=
  ⟨h.sub,h.longer,h.same,fun u size k i d v => sub u (h.allowed u size k i d v)⟩

def extension (L : LabelsAt P V) (x y : FinitePart V) : Value P where
  atCond p := retype (known L p) x ≤ retype (known L p) y
  down {q p} d h := retype_mono (a := known L p) (b := known L q)
    (fun _ _ t => Value.down _ d t) h
  regular {p} h := by
    obtain ⟨q,_,a⟩ := h p le_rfl
    refine ⟨a.sub,a.longer,a.same,fun u size sub i l g => ?_⟩
    apply Value.regular
    intro r d
    obtain ⟨t,v,b⟩ := h r d
    exact ⟨t,v,b.allowed u size sub i l g⟩

theorem extension_refl (x : FinitePart V) (p : P) : (extension L x x).atCond p :=
  le_refl (retype (known L p) x)

theorem extension_trans {x y z : FinitePart V}
    (h : (extension L x y).atCond p) (k : (extension L y z).atCond p) :
    (extension L x z).atCond p := le_trans (α := Q (known L p)) h k

theorem extension_min {x y : FinitePart V} (l : x ≤ y) (p : P) :
    (extension L x y).atCond p :=
  retype_mono (b := known L p) (fun _ => empty_subset _) l

def jointly (L : LabelsAt P V) (x y : FinitePart V) :=
  ⨆ z, extension L z x ⊓ extension L z y

def linkedAt (L : LabelsAt P V) (g : Mu → FinitePart V → Value P) (t : Mu → Value P) :=
  (⨅ a, ⨆ i : Ici a, t i.val) ⊓ ⨅ i, ⨅ j, ⨅ x, ⨅ y,
    (t i ⊓ (t j ⊓ (g i x ⊓ g j y)))ᶜ ⊔ jointly L x y

def knaster [Nonempty P] (L : LabelsAt P V) :=
  ((BooleanTest.Full.colors P).binary (Preparation.Semantics.domain P (FinitePart V)) fun g =>
    Limits.sequence g ⊓ ((BooleanTest.Full.colors P).existsRel (linkedAt L g))ᶜ)ᶜ

theorem knaster_value [Nonempty P] (cl : ShortClosed ℵ₁ P) (L : LabelsAt P V) :
    knaster L = ⊤ := by
  rw [knaster,Coordinates.binary_eq]
  apply top_unique
  intro p _ q _ g
  obtain ⟨r,_,f,h,b⟩ := (some_at ..).mp g q le_rfl
  obtain ⟨s,d,t,a⟩ := relative_linked cl h
  rw [Coordinates.existsRel_eq] at b
  apply b s d
  apply pick_at t
  simp only [linkedAt,linked,inf_at,all_at,imp_at,and_imp] at a ⊢
  refine ⟨a.1,fun i j x y u l c e v w => ?_⟩
  obtain ⟨z,m,n⟩ := (show Compatible x y from a.2 i j x y u l c e v w)
  exact pick_at z ⟨extension_min m _,extension_min n _⟩

end Continuum.Iteration.Prescribe
end
