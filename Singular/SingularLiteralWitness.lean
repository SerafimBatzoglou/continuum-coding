import SingularLiteralNext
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

def readM (c : Fin 3 → α) (L x y z t : α) (k : ℕ) (j : Bool) :=
  eventual c L ![x,y,z,t] k j

theorem read_value (A : Listed K limit (book ch) P) (e : LevelsAt g c)
    {z t : α} (hx : g x = ground P a) (hy : g y = ground P b)
    (hz : g z = ground P w) (ht : g t = ground P u) (k : ℕ) (j : Bool) :
    (eval g (readM c L x y z t k j)).atCond p ↔
      Diagram.Read (see A) p (listed (g L) a) (listed (g L) b) (listed (g L) w)
        (listed (g L) u) k j := by
  have v : ∀ i : Fin 4, g (![x,y,z,t] i) = ground P (![a,b,w,u] i) := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
    exact ht
  have m : (fun i => listed (g L) (![a,b,w,u] i)) =
      ![listed (g L) a,listed (g L) b,listed (g L) w,listed (g L) u] := by
    funext i
    fin_cases i <;> rfl
  rw [readM,eventual_iff A e v,m]
  rfl

def witness (c : Fin 3 → α) (s k L x d : α) :=
  someIn d ((Literal.test (nextM (some (c 0)) (some s) (some k) none (some d))).and
    (readM (some ∘ c) (some L) (some x) none (some x) (some x) 3 true))

theorem witness_iff (A : Listed K limit (book ch) P) (e : Params g c s k)
    (l : w ≤ K.ord) (hx : g x = ground P a) (hd : g d = ground P w) :
    (eval g (witness c s k L x d)).atCond p ↔
    ∀ q ≤ p, ∃ r ≤ q, ∃ b, Diagram.Next b w ∧
      Diagram.Read (see A) r (listed (g L) a) (listed (g L) b) (listed (g L) a)
        (listed (g L) a) 3 true := by
  have m := (Ordinal.card_le_card l).trans_eq (card_ord _)
  rw [witness,forces_some (initial m) hd]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro h
  apply exists_congr
  intro r
  apply and_congr_right
  intro hr
  simp only [and_eq,test_eq,inf_at]
  have n (b : Iio w) := next_value (e.up (ground P b.val)) l
    (show b.val < w from b.property) (y := none) (d := some d) rfl hd r
  have f (b : Iio w) := read_value (L := some L) (x := some x) (y := none)
    (z := some x) (t := some x) (p := r) A (addLevels e.correct (ground P b.val))
    (a := a) (b := b.val) (w := a) (u := a) hx rfl hx hx 3 true
  constructor
  · rintro ⟨b,i,j⟩
    exact ⟨b.val,(n b).mp i,(f b).mp j⟩
  rintro ⟨b,i,j⟩
  let v : Iio w := ⟨b,i.2.2.1⟩
  exact ⟨v,(n v).mpr i,(f v).mpr j⟩

end Singular.Signal.Literal
end
