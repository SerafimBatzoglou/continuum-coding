import SingularLiteralDisplay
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

theorem located (A : Listed K limit (book ch) P) (exact : Exact (see A))
    (e : Params g c s k) (ax : a.card ≤ K) (hx : g x = ground P a)
    (v : Displays (g L) (path (see A)) a) (p : P) :
    (eval g (locateM c s k L x)).atCond p := by
  have ax' : a < limit.ord := lt_ord.mpr (Order.lt_succ_iff.mpr ax)
  have l := width_small ax'
  apply locate_ok A e ax hx
  · rw [v.2]
    exact exact.1 _ _
  intro r
  have e₁ := v.meaning A ax r
  have z (i) (m : i < width a) : Means (see A) (listed (g L) i) i r := by
    have j := m.trans_le l
    rw [v.1 _ j]
    exact path_exact _ (j.trans Diagram.below) _
  obtain ⟨u,h⟩ := unmixed a r
  exact ⟨width_le _,l,(fits_iff exact e₁ z).mpr rfl,u,(compare_iff exact e₁ z u).mpr h⟩

def low (c : Fin 3 → α) (s k L : α) :=
  Existential.all k (locateM (some ∘ c) (some s) (some k) (some L) none)

theorem lower_sound (A : Listed K limit (book ch) P) (e : Params g c s k)
    (h : (eval g (low c s k L)).atCond p) : ListAt (see A) (listed (g L)) p := by
  rw [low,forces_all (initial (card_ord K).le) A.cap e.last] at h
  intro i l
  exact locate_sound (L := some L) (x := none) A (e.up (ground P i))
    (lt_ord.mp l).le rfl (h ⟨i,l⟩)

theorem lower_ok (A : Listed K limit (book ch) P) (valid : Exact (see A))
    (e : Params g c s k) (v : Displays (g L) (path (see A)) a) (p : P) :
    (eval g (low c s k L)).atCond p := by
  rw [low,forces_all (initial (card_ord K).le) A.cap e.last]
  intro i
  exact located (L := some L) (x := none) A valid (e.up (ground P i.val))
    (lt_ord.mp i.property).le rfl (v.lower i.property) p

end Singular.Signal.Literal
end
