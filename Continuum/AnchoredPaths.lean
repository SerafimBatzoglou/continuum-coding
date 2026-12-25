import Continuum.PathFamily

/-! # Continuing a family of requests from one prescribed node -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}

variable {B : Levels P θ ρ} {R : Index ρ → P → Prop}

variable {D : I → Iio h → Value P} {Y : I → Iio h → Path P ρ} {u v : Iio h}

def anchor (u : Iio h) (D : I → Iio h → Value P) : Option I → Iio h → Value P
  | none => fun v => Value.const P (u = v)
  | some a => D a

def start (x : Path P ρ) (Y : I → Iio h → Path P ρ) : Option I → Iio h → Path P ρ
  | none => fun _ => x
  | some a => Y a

theorem anchor_one (one : ∀ a u v q, (D a u).atCond q → (D a v).atCond q → u = v)
    (a : Option I) (v w : Iio h) (q : P) (m : (anchor u D a v).atCond q)
    (n : (anchor u D a w).atCond q) : v = w := by
  cases a
  · exact Eq.trans (Eq.symm m) n
  exact one _ _ _ _ m n

theorem Family.anchor (f : Family p B D Y) (m : Through p u.val (B u.val) x)
    (keep : ∀ a v, Agree p (min u.val v.val) x (Y a v)) :
    Family p B (Grove.anchor u D) (start x Y) := by
  constructor
  · intro q l a v t
    cases a
    · obtain rfl := show u = v from t
      exact m.down l
    exact f.valid q l _ v t
  intro q l a b v w t z
  cases a with
  | none =>
    obtain rfl := show u = v from t
    cases b with
    | none => exact Agree.refl _ _ _
    | some b => exact (keep b w).down l
  | some a =>
    cases b with
    | none =>
      obtain rfl := show u = w from z
      rw [min_comm]
      exact (keep a v).symm.down l
    | some b => exact f.matchOn q l a b v w t z

theorem Family.follow (f : Family p B D Y) (g : Normal p h B) (s : Resources P θ ρ)
    (small : #I < θ)
    (one : ∀ a u v q, (D a u).atCond q → (D a v).atCond q → u = v)
    (m : Through p u.val (B u.val) x)
    (keep : ∀ a v, Agree p (min u.val v.val) x (Y a v)) (v : Iio h) :
    ∃ y, Through p v.val (B v.val) y ∧ Agree p (min u.val v.val) x y ∧
      ∀ q ≤ p, ∀ a w, (D a w).atCond q → Agree q (min w.val v.val) (Y a w) y := by
  have sz : #(Option I) < θ := by
    rw [mk_option]
    exact add_lt_of_lt s.inf small (one_lt_aleph0.trans_le s.inf)
  obtain ⟨y,t,a⟩ := (f.anchor m keep).extend g s.bounded sz (anchor_one one) v
  exact ⟨y,t,a p le_rfl none u rfl,fun q l b => a q l (some b)⟩

end Continuum.Preparation.Batch.Grove
end
