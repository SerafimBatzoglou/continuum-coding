import OmegaAD.PatternSyntax

/-! Countable levels are numbered literally. Zero has only label zero.
At positive levels all naturals are labels. This normal form replaces
existential height and enumeration tables. -/
noncomputable section
namespace OmegaAD.Tree
open Continuum Value Forcing Pattern
variable {P : Type} [Preorder P]

def Label (a : I) (x : ℕ) : Prop := a = nat 0 → x = 0

abbrev Rel (P : Type) [Preorder P] := I → ℕ → I → ℕ → Value P
abbrev Forest (P : Type) [Preorder P] := I → Rel P

def index (i a : I) (x : ℕ) (b : I) (y : ℕ) : I :=
  ix (nat 7) (ix i (ix a (ix (nat x) (ix b (nat y)))))

def read (C : Forcing.Name P) : Forest P :=
  fun i a x b y => C (index i a x b y)

namespace Rel
variable (T : Rel P)

/-- The table holds the strict order. -/
def typed : Value P :=
  ⨅ a, ⨅ x, ⨅ b, ⨅ y, (T a x b y)ᶜ ⊔ const P (a < b ∧ Label a x ∧ Label b y)

def trans : Value P :=
  ⨅ a, ⨅ x, ⨅ b, ⨅ y, ⨅ c, ⨅ z, (T a x b y ⊓ T b y c z)ᶜ ⊔ T a x c z

def linear : Value P :=
  ⨅ a, ⨅ x, ⨅ b, ⨅ y, ⨅ c, ⨅ z, (T a x c z ⊓ T b y c z)ᶜ ⊔
    (((const P (a < b))ᶜ ⊔ T a x b y) ⊓ const P (a = b → x = y))

def project : Value P :=
  ⨅ a, ⨅ b, ⨅ y, (const P (a < b ∧ Label b y))ᶜ ⊔ ⨆ x, T a x b y

def extend : Value P :=
  ⨅ a, ⨅ x, ⨅ b, (const P (a < b ∧ Label a x))ᶜ ⊔ ⨆ y, T a x b y

def split : Value P :=
  ⨅ a, ⨅ x, ⨅ n : ℕ, (const P (Label a x))ᶜ ⊔
    ⨆ y, const P (n < y) ⊓ T a x (inc a) y

def hausdorff : Value P :=
  ⨅ c, ⨅ x, ⨅ y, (const P (c ∈ limits ∧ x ≠ y))ᶜ ⊔
    ⨆ a, ⨆ i, T a i c x ⊓ (T a i c y)ᶜ

def normal : Value P :=
  typed T ⊓ (trans T ⊓ (linear T ⊓ (project T ⊓ (extend T ⊓ (split T ⊓ hausdorff T)))))

end Rel

def regular (F : Forest P) : Value P := ⨅ i, Rel.normal (F i)

structure Ground where
  below : I → ℕ → I → ℕ → Prop
  typed : ∀ {a b x y}, below a x b y → a < b ∧ Label a x ∧ Label b y
  trans : ∀ {a b c x y z}, below a x b y → below b y c z → below a x c z
  linear : ∀ {a b c x y z}, below a x c z → below b y c z → a < b → below a x b y
  unique : ∀ {a b x y z}, below a x b z → below a y b z → x = y
  project : ∀ {a b y}, a < b → Label b y → ∃ x, below a x b y
  extend : ∀ {a b x}, a < b → Label a x → ∃ y, below a x b y
  split : ∀ {a x}, Label a x → ∀ n, ∃ y > n, below a x (inc a) y
  hausdorff : ∀ {c x y}, c ∈ limits → x ≠ y → ∃ a i, below a i c x ∧ ¬below a i c y

def Ground.name (T : Ground) (P : Type) [Preorder P] : Rel P :=
  fun a x b y => const P (T.below a x b y)

theorem Ground.normal (T : Ground) : Rel.normal (T.name P) = ⊤ := by
  apply Value.ext
  intro p
  refine iff_of_true ?_ True.intro
  simp only [Rel.normal,Rel.typed,Rel.trans,Rel.linear,Rel.project,Rel.extend,Rel.split,
    Rel.hausdorff,all_at,inf_at,imp_at]
  refine ⟨fun _ _ _ _ _ _ h => T.typed h,fun _ _ _ _ _ _ _ _ h => T.trans h.1 h.2,
    ?_,?_,?_,?_,?_⟩
  · intro a x b y c z _ _ h
    refine ⟨fun _ _ l => T.linear h.1 h.2 l,?_⟩
    change a = b → x = y
    rintro rfl
    exact T.unique h.1 h.2
  · intro a b y _ _ h
    obtain ⟨x,u⟩ := T.project h.1 h.2
    exact (some_at ..).mpr fun r _ => ⟨r,le_rfl,x,u⟩
  · intro a x b _ _ h
    obtain ⟨y,u⟩ := T.extend h.1 h.2
    exact (some_at ..).mpr fun r _ => ⟨r,le_rfl,y,u⟩
  · intro a x n _ _ h
    obtain ⟨y,w,u⟩ := T.split h n
    exact (some_at ..).mpr fun r _ => ⟨r,le_rfl,y,w,u⟩
  · intro c x y _ _ h
    obtain ⟨a,i,m,n⟩ := T.hausdorff h.1 h.2
    exact (some_at ..).mpr fun r _ => ⟨r,le_rfl,a,(some_at ..).mpr
      fun s _ => ⟨s,le_rfl,i,m,fun _ _ => n⟩⟩

end OmegaAD.Tree
