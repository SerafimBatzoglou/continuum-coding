import OmegaAD.CSPrime

/-! Exact Boolean tests for the relation on the mixed-stage alphabet.
Apart from the activation value, all quantifiers in the operations are
over fixed ground types. Real-coded types are unchanged at a jointly
distributive prefix. The same definitions at Unit will identify the
ordinary order. -/
noncomputable section
namespace OmegaAD.CS.Truth
open Continuum Value OmegaAD.Tree OmegaAD.Spec Set
variable {P : Type} [Preorder P] {p : P} {R : Rel P} {Γ Δ : Scroll P} {x y : Sheet P}

def good (R : Rel P) (Γ : Scroll P) : Value P :=
  const P (0 < Γ.dim) ⊓
  ((⨅ a, ⨅ u, ((Γ.row a).val u)ᶜ ⊔ const P (Γ.Legal a u)) ⊓
  (⨅ a, ⨅ b, ⨅ _ : Γ.start ≤ a, ⨅ _ : a < b, ⨅ u, ⨅ v, ⨅ f : ℕ → ℕ,
    ((Γ.row a).val u ⊓ ((Γ.row b).val v ⊓ ⨅ z, R a (f z) b z))ᶜ ⊔
    const P ((fun H => Word.map f '' H) '' v.val = u.val)))

theorem good_at : (good R Γ).atCond p ↔ Γ.Good R p := by
  simp only [good,inf_at,all_at,imp_at]
  constructor
  · rintro ⟨z,v,w⟩
    exact ⟨z,fun q k a u m => v a u q k m,
      fun q k a b l d u t m n f h => w a b l d u t f q k ⟨m,n,h⟩⟩
  · intro h
    exact ⟨h.pos,fun a u q k => h.valid q k a u,
      fun a b l d u v f q k y => h.coherent q k a b l d u v y.1 y.2.1 f y.2.2⟩

def ready (R : Rel P) (x : Sheet P) : Value P :=
  (⨅ a, ⨅ i, ⨅ b, ⨅ j, ⨅ _ : b ≤ x.ht, (R a i b j)ᶜ ⊔ const P (x.pay a i < x.pay b j)) ⊓
  ((⨅ Γ ∈ x.book, good R Γ) ⊓
  (const P (∀ Γ ∈ x.book, Γ.start ≤ x.ht) ⊓
    ⨅ Γ ∈ x.book, ⨅ u, ((Γ.row x.ht).val u)ᶜ ⊔
      const P (∀ H ∈ u.val, Fulfills H (x.pay x.ht))))

theorem ready_at : (ready R x).atCond p ↔ x.Ready R p := by
  simp only [ready,inf_at,all_at,imp_at,good_at]
  constructor
  · rintro ⟨s,g,e,h⟩
    exact ⟨fun q k a i b j t => s a i b j t q k,g,e,fun q k Γ m u => h Γ m u q k⟩
  · intro h
    exact ⟨fun a i b j t q k => h.strict q k a i b j t,h.good,h.early,
      fun Γ m u q k => h.honors q k Γ m u⟩

def same (Γ Δ : Scroll P) : Value P :=
  const P (Γ.start = Δ.start) ⊓ (const P (Γ.dim = Δ.dim) ⊓
    ⨅ a, ⨅ u, ⨅ v, ((Γ.row a).val u ⊓ (Δ.row a).val v)ᶜ ⊔ const P (u = v))

theorem same_at : (same Γ Δ).atCond p ↔ Same Γ Δ p := by
  simp only [same,inf_at,all_at,imp_at]
  exact ⟨fun ⟨e,d,h⟩ => ⟨e,d,fun a q k u v m n => h a u v q k ⟨m,n⟩⟩,
    fun h => ⟨h.start,h.dim,fun a u v q k m => h.agree a q k u v m.1 m.2⟩⟩

def refines (x y : Sheet P) : Value P :=
  const P (y.ht ≤ x.ht) ⊓ (const P (∀ a ≤ y.ht, x.pay a = y.pay a) ⊓
    ⨅ Γ ∈ y.book, ⨆ Δ : x.book, same Γ Δ.val)

theorem refines_at : (refines x y).atCond p ↔ Refines x y p := by
  simp only [refines,inf_at,all_at,some_at,same_at]
  constructor
  · rintro ⟨e,d,h⟩
    refine ⟨e,d,fun Γ m q k => ?_⟩
    obtain ⟨r,l,Δ,w⟩ := h Γ m q k
    exact ⟨r,l,_,Δ.property,w⟩
  · intro h
    refine ⟨h.ht,h.pay,fun Γ m q k => ?_⟩
    obtain ⟨r,l,Δ,t,w⟩ := h.promises Γ m q k
    exact ⟨r,l,⟨Δ,t⟩,w⟩

def live (A : Value P) (R : Rel P) (u : CS.Label P) (x : Sheet P) :=
  const P (u = some x) ⊓ (A ⊓ ready R x)

theorem live_at {A : Value P} {u : CS.Label P} :
    (live A R u x).atCond p ↔ Live A R u p x := by
  simp only [live,inf_at,ready_at]
  exact Iff.rfl

theorem order (A : Value P) (R : Rel P) (u v : CS.Label P) :
    (system A R).le u v =
      ⨅ y, (live A R v y)ᶜ ⊔ ⨆ x, live A R u x ⊓ refines x y := by
  apply Value.ext
  intro p
  simp only [all_at,imp_at,some_at,inf_at,refines_at,live_at]
  constructor
  · intro h y q l t s k
    exact h s (k.trans l) y (t.down k)
  · intro h q l y t
    exact h y q l t q le_rfl

end OmegaAD.CS.Truth
