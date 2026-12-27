import OmegaAD.OldCertificate
import Continuum.RegularClosure

/-! Local height arguments. A countable partition of a cofinal family has
a cofinal part on some stronger cone. Simultaneous club hits for embeddings
use exactly the same closure-points hypothesis. -/
noncomputable section
namespace OmegaAD.Tree
open Continuum Value StationaryName Cardinal Logic
variable {X P : Type} [Preorder P] {p q : P} {n : ℕ}

def High (D : I → X → P → Prop) (p : P) : Prop :=
  ∀ q ≤ p, ∀ i : I, ∃ r ≤ q, ∃ a > i, ∃ x, D a x r

def Persistent (D : I → X → P → Prop) :=
  ∀ ⦃a x p q⦄, q ≤ p → D a x p → D a x q

theorem High.down {D : I → X → P → Prop} (h : High D p) (l : q ≤ p) :
    High D q := fun r k => h r (k.trans l)

theorem high_color (cp : ClosurePoints ℵ₁ P) {D : ℕ → I → X → P → Prop}
    (m : ∀ n, Persistent (D n)) (h : High (fun a x r => ∃ n, D n a x r) p) :
    ∃ q ≤ p, ∃ n, High (D n) q := by
  by_contra! bad
  let G (n : ℕ) (i : I) (q : P) := ∀ r ≤ q, ∀ a > i, ∀ x, ¬D n a x r
  let F (n : ℕ) (_ : I) := RegularIn.Least (G n)
  have dense (n : ℕ) (q : P) (l : q ≤ p) : ∃ r ≤ q, ∃ a, F n (nat 0) a r := by
    apply RegularIn.minimize
    have t := bad q l n
    unfold High at t
    push Not at t
    exact t
  have one (n : ℕ) (i j k : I) (q r : P) (a : F n i j q) (b : F n i k r)
      (u : Compatible q r) : j = k := by
    obtain ⟨t,d,e⟩ := u
    rcases lt_trichotomy j k with lt|eq|gt
    · exact (b.2 _ lt t e (fun s w => a.1 s (w.trans d))).elim
    · exact eq
    · exact (a.2 _ gt t d (fun s w => b.1 s (w.trans e))).elim
  obtain ⟨q,k,i,lt,z⟩ := cp ℕ (mk_nat.trans_lt aleph0_lt_aleph_one) F one p (nat 0)
  obtain ⟨r,l,a,ia,x,n,u⟩ := h q k i
  obtain ⟨s,t,j,f⟩ := dense n r (l.trans k)
  exact f.1 s le_rfl a ((z n _ lt j s (t.trans l) f).trans ia) x (m n t u)

theorem clubs (cp : ClosurePoints ℵ₁ P) {c : X → Forcing.Name P} [Finite X]
    (h : ∀ j, ClubAt (c j) p) (l : q ≤ p) (b : I) :
    ∃ r ≤ q, ∃ a > b, ∀ j, (c j a).atCond r := by
  obtain ⟨r,k,a,lt,g⟩ := cp X (mk_le_aleph0.trans_lt aleph0_lt_aleph_one)
    (fun j => nextHit (c j)) (fun _ => hit_unique _) q b
  exact ⟨r,k,a,lt,fun j => closed_hit regular_mu (h j) (k.trans l) lt (g j)⟩

theorem choose_fin {Y : Fin n → Type} {D : ∀ j, Y j → P → Prop}
    (down : ∀ j x, ∀ {p q}, q ≤ p → D j x p → D j x q)
    (h : ∀ j, ∀ q ≤ p, ∃ r ≤ q, ∃ x, D j x r) :
    ∃ q ≤ p, ∃ f : ∀ j, Y j, ∀ j, D j (f j) q := by
  classical
  choose v _ y _ using fun j => h j p le_rfl
  have step (s : Finset (Fin n)) : ∃ q ≤ p, ∃ f : ∀ j, Y j, ∀ j ∈ s, D j (f j) q := by
    induction s using Finset.induction_on with
    | empty => exact ⟨p,le_rfl,y,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨q,k,f,u⟩ := ih
      obtain ⟨r,l,x,w⟩ := h j q k
      refine ⟨r,l.trans k,Function.update f j x,?_⟩
      intro i hi
      by_cases g : i = j
      · subst i
        rwa [Function.update_self]
      · rw [Function.update_of_ne g]
        exact down _ _ l (u i ((Finset.mem_insert.mp hi).resolve_left g))
  obtain ⟨q,k,f,u⟩ := step Finset.univ
  exact ⟨q,k,f,fun j => u j (Finset.mem_univ _)⟩

end OmegaAD.Tree
