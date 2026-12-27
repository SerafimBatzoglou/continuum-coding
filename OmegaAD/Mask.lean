import OmegaAD.Naturals

/-! Only the OOE rows need to use additional information. The remaining
quadruples are pure bounded tests. -/
noncomputable section
namespace OmegaAD.Pattern
open Continuum Value Forcing
variable {P : Type} [Preorder P] {p q : P} {a b c d : I}

def freeQ (a b c : I) := odd a = true ∧ odd b = true ∧ odd c = false

def pureQ (a b c d : I) :=
  (odd a = odd b ∧ odd a = odd c ∧ odd a = odd d) ∨
  (odd a = true ∧ odd b = false ∧ odd c = true ∧ odd d = false) ∨
  (odd a = true ∧ odd b = false ∧ odd c = false ∧ odd d = true) ∨
  (odd a = false ∧ odd b = false ∧ odd c = true ∧ odd d = true ∧ Start a) ∨
  (odd a ≠ odd b ∧ odd c = true ∧ odd d = true ∧ inc a = b)

def mask (C : Forcing.Name P) : Value P :=
  ⨅ a, ⨅ b, ⨅ c, ⨅ d, (const P (Four a b c d ∧ ¬freeQ a b c))ᶜ ⊔
    bi (quad C a b c d) (const P (pureQ a b c d))

def column (C : Forcing.Name P) (p : P) : Column :=
  build fun a b c d => (quad C a b c d).atCond p

theorem reads (C : Forcing.Name P) (p : P) : ReadsColumn C (column C) p :=
  fun q _ _ _ _ _ f => (build_Q (fun a b c d => (quad C a b c d).atCond q) f).symm

theorem masked {C : Forcing.Name P} (h : (mask C).atCond p)
    (f : Four a b c d) (l : ¬freeQ a b c) :
    Q (column C p) a b c d ↔ pureQ a b c d := by
  simp only [mask,all_at,imp_at,bi_at] at h
  exact (build_Q _ f).trans (h a b c d p le_rfl ⟨f,l⟩ p le_rfl)

theorem rule {C : Forcing.Name P} (h : (mask C).atCond p) : Rule (column C p) where
  small _ _ e := Or.inl e
  bound := build_bound _
  same := by
    intro a b c d f x y z
    have e : ¬freeQ a b c := by
      unfold freeQ
      rw [← y]
      cases odd a <;> simp
    exact (masked h f e).mpr (Or.inl ⟨x,y,z⟩)
  eoeo := by
    intro a b c d f x y z t
    rw [masked h f (by simp [freeQ,x])]
    simp [pureQ,x,y,z,t]
  oeee := by
    intro a b c d f x y z t
    rw [masked h f (by simp [freeQ,y])]
    simp [pureQ,x,y,z,t]
  oeoe := by
    intro a b c d f x y z t
    rw [masked h f (by simp [freeQ,y])]
    simp [pureQ,x,y,z,t]
  oeeo := by
    intro a b c d f x y z t
    rw [masked h f (by simp [freeQ,y])]
    simp [pureQ,x,y,z,t]
  eeoo := by
    intro a b c d f x y z t
    rw [masked h f (by simp [freeQ,x])]
    simp [pureQ,x,y,z,t]
  next := by
    intro a b c d f ne z t
    rw [masked h f (by simp [freeQ,z])]
    cases x : odd a <;> cases y : odd b <;> simp [x,y] at ne
    all_goals simp [pureQ,x,y,z,t]

theorem source_pure (e : Table) (f : Four a b c d) (l : ¬freeQ a b c) :
    Q (source e) a b c d ↔ pureQ a b c d := by
  rw [source,ground,build_Q _ f]
  unfold spec pureQ
  unfold freeQ at l
  cases x : odd a <;> cases y : odd b <;> cases z : odd c <;> cases odd d <;>
    simp_all only [Bool.false_eq_true,Bool.true_eq_false,not_false_eq_true,not_true_eq_false,
      and_self,or_self,true_and,false_and,and_true,and_false,false_or,or_true,or_false,
      ne_eq,iff_self]

theorem check_mask {C : Bits} {e : Table}
    (h : ∀ a b c d, Four a b c d → (index4 a b c d ∈ C ↔ Q (source e) a b c d)) :
    mask (Forcing.check P C) = ⊤ := by
  apply Value.ext
  intro p
  refine iff_of_true ?_ True.intro
  simp only [mask,all_at,imp_at,bi_at]
  intro a b c d _ _ g _ _
  exact (h a b c d g.1).trans (source_pure e g.1 g.2)

end OmegaAD.Pattern
