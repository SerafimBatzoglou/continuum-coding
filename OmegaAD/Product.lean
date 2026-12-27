import OmegaAD.Tuples

/-! Ordinary level products. A universal set is traced on legal tuples.
Cofinality is tested in height, which is enough for countable levels. -/
noncomputable section
namespace OmegaAD.Tree
open Continuum Value Logic Forcing
variable {P : Type} [Preorder P] {n : ℕ}

def encode : {n : ℕ} → Vec I n → I
  | 0, _ => nat 0
  | _+1, v => ix (v 0) (encode (Fin.tail v))

theorem encode_inj : Function.Injective (encode (n := n)) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro x y h
    rw [encode,encode] at h
    obtain ⟨e,t⟩ := ix_inj h
    exact (Fin.cons_self_tail x).symm.trans (by rw [e,ih t,Fin.cons_self_tail])

def nums (x : Vec ℕ n) : I := encode (nat ∘ x)
theorem nums_inj : Function.Injective (nums (n := n)) :=
  fun _ _ e => funext fun i => nat.injective (congrFun (encode_inj e) i)

def tuplePos (a : I) (x : Vec ℕ n) := ix a (nums x)
def colorPos (v : Vec I n) (a : I) (x : Vec ℕ n) (k : ℕ) : I :=
  ix (nat 8) (ix (nat n) (ix (encode v) (ix (tuplePos a x) (nat k))))

def Labels (a : I) (x : Vec ℕ n) := ∀ i, Label a (x i)

abbrev Product (P : Type) [Preorder P] (n : ℕ) :=
  I → Vec ℕ n → I → Vec ℕ n → Value P

def level (F : Forest P) (v : Vec I n) : Product P n :=
  fun a x b y => ⨅ i, F (v i) a (x i) b (y i)

def member (Y : Forcing.Name P) (a : I) (x : Vec ℕ n) :=
  const P (Labels a x) ⊓ Y (tuplePos a x)

def high (n : ℕ) (Y : Forcing.Name P) :=
  ⨅ i, ⨆ a, ⨆ x : Vec ℕ n, const P (i < a) ⊓ member Y a x

def pair (R : Product P n) (Y : Forcing.Name P) (positive : Bool) :=
  ⨆ a, ⨆ x, ⨆ b, ⨆ y,
    (const P (a < b) ⊓ (member Y a x ⊓ member Y b y)) ⊓
      if positive then R a x b y else (R a x b y)ᶜ

def susTest (R : Product P n) (Y : Forcing.Name P) :=
  (high n Y)ᶜ ⊔ (pair R Y true ⊓ pair R Y false)

def Sus (R : Product P n) := ⨅ Y, susTest R Y

abbrev Color (P : Type) [Preorder P] (n : ℕ) := I → Vec ℕ n → ℕ → Value P

def color (C : Forcing.Name P) (v : Vec I n) : Color P n :=
  fun a x k => C (colorPos v a x k)

def special (R : Product P n) (f : Color P n) : Value P :=
  (⨅ a, ⨅ x, (const P (Labels a x))ᶜ ⊔ ⨆ k, f a x k) ⊓
  (⨅ a, ⨅ x, ⨅ b, ⨅ y, ⨅ k, (R a x b y ⊓ (f a x k ⊓ f b y k))ᶜ)

/-- A compatible multivalued coloring is sufficient. No choices from fibers
are made by a formula. -/
def ordinary (C Y : Forcing.Name P) (v : Vec I n) (flag : Value P) : Value P :=
  let R := level (read C) v
  (const P (StrictMono v))ᶜ ⊔
    ((flagᶜ ⊔ susTest R Y) ⊓ (flag ⊔ special R (color C v)))

def tag (C : Forcing.Name P) : {k : ℕ} → Vec I k → Value P
  | 4, v => quad C (v 0) (v 1) (v 2) (v 3)
  | 5, _ => ⊥
  | _, _ => ⊤

def stage (n : ℕ) (C Y : Forcing.Name P) :=
  ⨅ v : Vec I n, ordinary C Y v (tag C v)

def tests : Logic.Trees :=
  fun C Y => regular (read C) ⊓ (stage 1 C Y ⊓ (stage 2 C Y ⊓ (stage 3 C Y ⊓
    (stage 4 C Y ⊓ stage 5 C Y))))

end OmegaAD.Tree
