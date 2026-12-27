import SingularLiteralBind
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

def signed (j : Bool) (t : Mat α) := if j then t else t.neg

theorem signed_truth (j : Bool) (t : Mat α) :
    truth (signed j t) g = lit (truth t g) j := by
  cases j
  · exact Compiled.t_neg _ _
  rfl

def entry (L x y z : α) (j : Bool) : Existential α :=
  .ex ((test (Language.Matrix.pair none (some y) (some z))).and
    (test (signed j (Language.Matrix.link (some L) (some x) none))))

theorem member_sign {u v Z : Obj P} (e : (u =ᴮ v).atCond p) (j : Bool)
    (m : (lit (u ∈ᴮ Z) j).atCond p) : (lit (v ∈ᴮ Z) j).atCond p := by
  cases j with
  | true => exact mem_subst e (eq_refl _ _) m
  | false =>
    intro q l n
    exact m q l (mem_subst (eq_flip (Value.down _ l e)) (eq_refl _ _) n)

theorem entry_eq (L x y z : α) (j : Bool) (hy : Packed K (g y)) (hz : Packed K (g z)) :
    eval g (entry L x y z j) =
      lit (bSet.pair (g x) (bSet.pair (g y) (g z)) ∈ᴮ g L) j := by
  rw [entry,ex_eq]
  simp only [and_eq,test_eq,truth_pair,signed_truth,truth_link,Language.Matrix.add_some,Language.Matrix.add_none]
  apply le_antisymm
  · apply iSup_le
    intro w p h
    exact member_sign (pair_of_eq (eq_refl _ _) h.1) j h.2
  · exact le_iSup_of_le (⟨_,Packed.pair big hy hz⟩ : Candidates K P)
      (fun p m => ⟨eq_refl _ _,m⟩)

def listed (L : Obj P) (x : Ordinal.{0}) : Path P :=
  fun a n => bSet.pair (ground P x) (bSet.pair (ground P (rank a)) (ground P n)) ∈ᴮ L

theorem entry_at {L x y z : α} {u : H₁} {n : ℕ}
    (b : g x = ground P a) (c : g y = ground P (rank u)) (d : g z = ground P n) (j : Bool) :
    eval g (entry L x y z j) = lit (listed (g L) a u n) j := by
  have hy : Packed K (g y) := by
    rw [c]
    exact Packed.ground_packed big _ ((lt_ord.mp (rank_lt u)).le.trans enough)
  have hz : Packed K (g z) := by
    rw [d]
    exact Packed.ground_packed big _ ((Ordinal.card_le_card (Ordinal.natCast_lt_omega0 n).le).trans
      (Ordinal.card_omega0.le.trans big))
  rw [entry_eq _ _ _ _ _ hy hz,b,c,d]
  rfl

end Singular.Signal.Literal
end
