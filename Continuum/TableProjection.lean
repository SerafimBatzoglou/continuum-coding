import Continuum.TableVisits

/-! # Projected tables decide their named bits even against new clubs -/

noncomputable section
namespace Continuum.Table
open Cardinal Set Value BooleanTest
variable {ρ κ μ : Cardinal.{0}} {P R I : Type} [Preorder P] [Preorder R]
    {d : Address ρ → Value P} {a b : Address ρ → Bool}

open StationaryName
open FiniteHeight (base Points)
open FiniteHeight.Tower.Eval (Cells hit)
variable {i : ℕ}

theorem lift_club (π : Projection R P) {C : Name ρ P} {r : R} (h : ClubAt C (π.proj r)) :
    ClubAt (fun j => pull π (C j)) r := by
  constructor
  · intro j
    rw [← pull_join π (fun a : Ici j => C a.val)]
    exact h.1 j
  intro q l j m u
  rw [← pull_join π (fun a : Iio j => C a.val)] at m
  refine h.2 _ (π.mono l) j m ?_
  intro k b
  have g := u k b
  rw [← pull_join π (fun a : Ioo k j => C a.val)] at g
  exact g

theorem pull_lit (π : Projection R P) (x : Value P) (t : Bool) :
    pull π (lit x t) = lit (pull π x) t := by
  cases t
  · apply Value.ext
    intro r
    constructor
    · exact fun h s l => h _ (π.mono l)
    · intro h p l e
      obtain ⟨s,k,v⟩ := π.lift r p l
      exact h s k (x.down v e)
  · rfl

def Decodes (X : Cells i P) (f : Address (base i) → Value P) :=
  (∀ p, FiniteHeight.Tower.Eval.Functional X p) ∧
  ∀ j, ∃ C : Name (base i) P, (∀ p, ClubAt C p) ∧
    ∀ x b, C x ⊓ lit (f j) b ≤ X x (column (enumeration j) x) b

theorem Decodes.lift {X : Cells i P} {f : Address (base i) → Value P}
    (h : Decodes X f) (π : Projection R P) :
    Decodes (fun x y b => pull π (X x y b)) (fun j => pull π (f j)) := by
  refine ⟨fun p q l => h.1 _ _ (π.mono l),?_⟩
  intro j
  obtain ⟨C,g,v⟩ := h.2 j
  refine ⟨_,fun p => lift_club π (g _),?_⟩
  intro x b
  rw [← pull_lit]
  exact fun p e => v _ _ _ e

theorem Decodes.exact {X : Cells i P} {f : Address (base i) → Value P}
    (h : Decodes X f) (reg : RegularHeight (base i)) (cl : ClosurePoints (base i) P)
    (j : Address (base i)) (b : Bool) : hit X j b = lit (f j) b := by
  obtain ⟨C,g,v⟩ := h.2 j
  apply Value.ext
  intro p
  constructor
  · intro e
    apply Value.regular
    intro q l
    obtain ⟨r,k,D,u,w⟩ := e q l
    obtain ⟨i₀⟩ := Index.nonempty reg.unct.le
    obtain ⟨s,a,x,_,m,n⟩ := meet_clubs reg cl (g r) u i₀
    obtain ⟨t,z,g'⟩ := Value.casesAt (f j) s
    obtain ⟨b',h'⟩ : ∃ b', (lit (f j) b').atCond t :=
      g'.elim (fun d => ⟨true,d⟩) (fun d => ⟨false,d⟩)
    have eq := h.1 t t le_rfl _ _ _ _ (w _ (z.trans a) x (Value.down _ z n))
      (v x b' t ⟨Value.down _ z m,h'⟩)
    exact ⟨t,z.trans (a.trans k),eq.symm ▸ h'⟩
  · intro e q l
    exact ⟨q,le_rfl,C,g q,fun r k x a => v _ _ _ ⟨a,Value.down _ (k.trans l) e⟩⟩

theorem Step.decodes (reg : RegularHeight (base i)) (d : Address (base i) → Value P) :
    Decodes (i := i) (written d) (fun j => pull (prior d) (d j)) := by
  refine ⟨fun _ _ _ _ _ _ _ => unique_value,fun j => ⟨visited d j,visit_club reg j,?_⟩⟩
  intro x b
  rw [← pull_lit]
  exact visit_bit _ _ _

end Continuum.Table
end
