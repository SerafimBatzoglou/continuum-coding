import Continuum.DenseChoices

/-! # Unions of compatible partially specified named paths -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


variable {A : Index ρ → Path P ρ → P → Prop}

structure Prefixes (p : P) (h : Index ρ) (T : Level P θ ρ)
    (A : Index ρ → Path P ρ → P → Prop) : Prop where
  down : ∀ i x q r, r ≤ q → A i x q → A i x r
  bound : ∀ i x q, A i x q → i ≤ h
  valid : ∀ q ≤ p, ∀ i x, A i x q → Through q i T x
  same : ∀ q ≤ p, ∀ i j x y, A i x q → A j y q → Agree q (min i j) x y

def unite (A : Index ρ → Path P ρ → P → Prop) : Path P ρ :=
  fun j => Value.close fun q => ∃ i x, j < i ∧ A i x q ∧ (x j).atCond q

theorem Prefixes.agree (f : Prefixes p h T A) (l : q ≤ p) (m : A i x q) :
    Agree q i (unite A) x := by
  intro j t r d
  constructor
  · intro n
    apply Value.regular
    intro s v
    obtain ⟨z,e,k,y,u,b,w⟩ := n s v
    have zq := e.trans (v.trans d)
    exact ⟨z,e,(f.same z (zq.trans l) k i y x b (f.down _ _ _ _ zq m)
      j (lt_min u t) z le_rfl).mp w⟩
  exact fun n s v => ⟨s,le_rfl,i,x,t,f.down _ _ _ _ (v.trans d) m,Value.down _ v n⟩

theorem Prefixes.extend (f : Prefixes p h T A) (g : Good p h T)
    (reg : RegularHeight ρ) (few : Few p θ (fun i q => ∃ x, A i x q)) :
    ∃ y, Through p h T y ∧ ∀ q ≤ p, ∀ i x, A i x q → Agree q i x y := by
  have := reg.no_max
  obtain ⟨k,t⟩ := exists_gt h
  obtain ⟨j,d,min⟩ := wellFounded_lt.has_min (Ioi h) ⟨k,t⟩
  have n : Normal p j (fun _ => T) :=
    ⟨fun _ u => g.cut (le_of_not_gt (fun v => min _ v u)),fun _ _ _ _ _ _ _ => Iff.rfl⟩
  have v : Fits p (fun _ => T) (unite A) (fun i q => ∃ x, A i x q) := by
    rintro q l i ⟨x,m⟩
    exact (f.valid _ l i x m).change (f.agree l m).symm
  obtain ⟨y,a,b⟩ := fit_extension n d v (by
    rintro i q ⟨x,m⟩; exact f.bound i x q m) few (by
      rintro i q r l ⟨x,m⟩; exact ⟨x,f.down i x q r l m⟩)
  exact ⟨y,a,fun q l i x m => (f.agree l m).symm.trans (b q l i ⟨x,m⟩)⟩

theorem Through.extend (g : Good p h T) (reg : RegularHeight ρ) (inf : ℵ₀ ≤ θ)
    (m : Through p i T x) (l : i ≤ h) :
    ∃ y, Through p h T y ∧ Agree p i x y := by
  have f : Prefixes p h T (fun j y _ => j = i ∧ y = x) := by
    refine ⟨fun _ _ _ _ _ a => a,?_,?_,?_⟩
    · rintro _ _ _ ⟨rfl,rfl⟩; exact l
    · rintro _ d _ _ ⟨rfl,rfl⟩; exact m.down d
    rintro _ _ _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    exact .refl _ _ _
  obtain ⟨y,v,e⟩ := f.extend g reg (by
    intro q _
    refine ⟨q,le_rfl,{i},by rw [mk_singleton]; exact one_lt_aleph0.trans_le inf,?_⟩
    rintro _ _ _ ⟨_,rfl,_⟩
    rfl)
  exact ⟨y,v,e p le_rfl i x ⟨rfl,rfl⟩⟩

end Continuum.Preparation.Batch.Grove
end
