import OmegaAD.Active

/-! Finite support, finite values. The common underlying set stays fixed
throughout the recursion on the rules. -/
noncomputable section
namespace OmegaAD.FS
open Continuum Forcing Selection Set Cardinal
abbrev J := Index Lambda
abbrev Raw := Cohen (J × Node) ℕ
abbrev Rules := J → Node → Node → Set Raw

variable {p q r : Raw} {A B : Set J} {i : J} {S U : Rules}

def dom (p : Raw) : Set J := Prod.fst '' p.supp

theorem finite (p : Raw) : (dom p).Finite := p.fin.image _

theorem used {x k} (m : p.val (i,x) = some k) : i ∈ dom p :=
  ⟨_,Partial.mem m,rfl⟩

def block (p : Raw) (i : J) : Piece where
  val x := p.val (i,x)
  fin := (p.fin.image Prod.snd).subset fun x h => ⟨(i,x),h,rfl⟩

theorem mono (h : p ≤ q) (i : J) : block p i ≤ block q i := fun x m => h (i,x) m

def cut (p : Raw) (A : Set J) : Raw := p.restrict (Prod.fst ⁻¹' A)

theorem cut_val {x k} : (cut p A).val (i,x) = some k ↔ p.val (i,x) = some k ∧ i ∈ A :=
  Partial.cut _

theorem cut_le (p : Raw) (A : Set J) : p ≤ cut p A := Partial.lift p _

theorem cut_dom (p : Raw) (A : Set J) : dom (cut p A) ⊆ A := by
  rintro _ ⟨x,h,rfl⟩
  exact ((Partial.restrict_iff _).mp h).2

theorem cut_below (d : dom q ⊆ A) (h : p ≤ q) : cut p A ≤ q :=
  Partial.cover (fun x m => d ⟨x,m,rfl⟩) h

theorem cut_mono (h : p ≤ q) (A : Set J) : cut p A ≤ cut q A :=
  cut_below (cut_dom ..) (h.trans (cut_le q A))

def Valid (S : Rules) (p : Raw) :=
  ∀ i x y k, p.val (i,x) = some k → p.val (i,y) = some k →
    ∃ r ∈ S i x y, dom r ⊆ Iio i ∧ p ≤ r

theorem Valid.change (v : Valid S p) (eq : ∀ i ∈ dom p, U i = S i) : Valid U p := by
  intro i x y k a b
  rw [eq i (used a)]
  exact v i x y k a b

theorem Valid.cut (v : Valid S p) (init : IsLowerSet A) : Valid S (FS.cut p A) := by
  intro i x y k a b
  obtain ⟨r,m,d,h⟩ := v i x y k (cut_val.mp a).1 (cut_val.mp b).1
  exact ⟨r,m,d,cut_below (fun _ j => init (le_of_lt (d j)) (cut_val.mp a).2) h⟩

abbrev Stage (S : Rules) (A : Set J) := {p : Raw // Valid S p ∧ dom p ⊆ A}

def empty (S : Rules) (A : Set J) : Stage S A :=
  by
    refine ⟨⊤,?_,?_⟩
    · intro _ _ _ _ u
      cases u
    · rintro _ ⟨x,h,_⟩
      exact (h rfl).elim

instance (S : Rules) (A : Set J) : Nonempty (Stage S A) := ⟨empty S A⟩

def prior (S : Rules) (i : J) : Rules := fun j => if j < i then S j else fun _ _ => ∅

theorem prior_eq {j : J} (h : j ∈ Iio i) : prior S i j = S j := by
  simp [prior,show j < i from h]

end OmegaAD.FS
