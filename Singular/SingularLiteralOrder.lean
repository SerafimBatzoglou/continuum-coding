import SingularLiteralCompare
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Literal
open Continuum Cardinal Value Set SmallName Internal Language
open Language.Matrix (add)
open Continuum.Index (rank rank_lt ofOrd rank_ofOrd rank_inj)
open BooleanTest (lit)
local notation "Ix" => Continuum.Index
local notation "H₁" => Continuum.Index ℵ₁
local notation "Mat" => Language.Matrix
variable {P : Type} [Preorder P] [Nonempty P] {α β : Type} {I : Type*} {g : α → Obj P}
    {p q : P} {a b : Ordinal.{0}} {i j : α}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Diagram Stage Address
variable {ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁} {A : Listed K limit (book ch) P}
  {c : Fin 3 → α}

variable {s k d x y L : α} {w u : Diagram.O}

variable {m z l t : α} {v : Diagram.O}

def orderM (c : Fin 3 → α) (L x d m : α) : Existential α :=
  (.all d
    (.all (some x)
    (.all (some (some d))
    (.all (some (some (some x)))
    (compareM (some ∘ (some ∘ (some ∘ (some ∘ c)))) (some (some (some (some L)))) (some (some (some (some x))))
      (some (some (some (some m)))) (some (some (some none))) (some (some none)) (some none) none)))))

theorem order_all (A : Listed K limit (book ch) P) (h : LevelsAt g c)
    (ax : a.card ≤ K) (dw : w.card ≤ K) (hx : g x = ground P a) (hd : g d = ground P w) :
    (eval g (orderM c L x d m)).atCond p ↔
      ∀ y : Iio w, ∀ z : Iio a, ∀ l : Iio w, ∀ t : Iio a, ∀ q ≤ p,
        (pairing (g m) y.val z.val).atCond q → (pairing (g m) l.val t.val).atCond q →
        Diagram.Read (see A) q (listed (g L) a) (listed (g L) y.val) (listed (g L) l.val)
          (listed (g L) a) 4 (decide (z.val < t.val)) := by
  unfold orderM
  rw [forces_all (initial dw) A.cap (i := d)
    (g := g) hd]
  apply forall_congr'
  intro y
  rw [forces_all (initial ax) A.cap (i := (some x))
    (g := (add g (ground P y.val))) hx]
  apply forall_congr'
  intro z
  rw [forces_all (initial dw) A.cap (i := (some (some d)))
    (g := (add (add g (ground P y.val)) (ground P z.val))) hd]
  apply forall_congr'
  intro l
  rw [forces_all (initial ax) A.cap (i := (some (some (some x))))
    (g := (add (add (add g (ground P y.val)) (ground P z.val)) (ground P l.val))) hx]
  apply forall_congr'
  intro t
  exact compare_value A (addLevels (addLevels (addLevels (addLevels h _) _) _) _) (a := a) (b := y.val)
    (u := z.val) (w := l.val) (v := t.val) hx rfl rfl rfl rfl

theorem order_iff (A : Listed K limit (book ch) P) (h : LevelsAt g c)
    (ax : a.card ≤ K) (dw : w.card ≤ K) (hx : g x = ground P a) (hd : g d = ground P w) :
    (eval g (orderM c L x d m)).atCond p ↔
      ChecksOrder (see A) (listed (g L)) (listed (g L) a) (relate (g m) w a) p := by
  rw [order_all A h ax dw hx hd]
  constructor
  · intro e y z l t q k i j
    exact e ⟨y,i.1⟩ ⟨z,i.2.1⟩ ⟨l,j.1⟩ ⟨t,j.2.1⟩ q k i.2.2 j.2.2
  intro e y z l t q k i j
  exact e k ⟨y.property,z.property,i⟩ ⟨l.property,t.property,j⟩

end Singular.Signal.Literal
end
