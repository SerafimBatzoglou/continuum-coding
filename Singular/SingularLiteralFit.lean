import SingularLiteralWitness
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

omit [Nonempty P] in
theorem left_at {u v : Value P} (h : u.atCond p) : (u ⊔ v).atCond p :=
  (show u ≤ u ⊔ v from le_sup_left) p h

omit [Nonempty P] in
theorem right_at {u v : Value P} (h : v.atCond p) : (u ⊔ v).atCond p :=
  (show v ≤ u ⊔ v from le_sup_right) p h

def fit (c : Fin 3 → α) (s k L x d : α) :=
  let ask (m : Mat α) (n : ℕ) := (Literal.test m).and (readM c L x x x x n true)
  (ask (emptyM d) 0).or ((ask (.eq d (c 0)) 1).or
    ((ask (.eq d k) 2).or (witness c s k L x d)))

theorem fit_eq (A : Listed K limit (book ch) P) (e : Params g c s k)
    (l : w ≤ K.ord) (hx : g x = ground P a) (hd : g d = ground P w) :
    (eval g (fit c s k L x d)).atCond p ↔
    ∀ q ≤ p, ∃ r ≤ q, Fits (see A) (listed (g L)) (listed (g L) a) w r := by
  have uno (t : P) := read_value (p := t) (L := L) A e.correct hx hx hx hx
  have first (t : P) := empty_iff hd l t
  have mid (t : P) : (truth (Language.Matrix.eq d (c 0)) g).atCond t ↔
      w = (ℵ₀).ord := by rw [eq_test hd (zero e.correct),ord_aleph0]
  have last (t : P) := eq_test hd e.last t
  simp only [fit,or_eq,and_eq,test_eq]
  constructor
  · intro v q h
    obtain ⟨r,m,z|u⟩ := v q h
    · exact ⟨r,m,.inl ⟨(first r).mp z.1,(uno r _ _).mp z.2⟩⟩
    obtain ⟨t,k',z|j⟩ := u r le_rfl
    · exact ⟨t,k'.trans m,.inr (.inl ⟨(mid t).mp z.1,(uno t _ _).mp z.2⟩)⟩
    obtain ⟨y,n,z|f⟩ := j t le_rfl
    · exact ⟨y,n.trans (k'.trans m),.inr (.inr (.inl ⟨(last y).mp z.1,(uno y _ _).mp z.2⟩))⟩
    obtain ⟨b,o,g'⟩ := (witness_iff A e l hx hd).mp f y le_rfl
    exact ⟨b,o.trans (n.trans (k'.trans m)),.inr (.inr (.inr g'))⟩
  intro v
  apply Value.regular
  intro q h
  obtain ⟨r,m,z⟩ := v q h
  refine ⟨r,m,?_⟩
  rcases z with ⟨u,b⟩|⟨u,b⟩|⟨u,b⟩|⟨y,t,b⟩
  · exact left_at ⟨(first r).mpr u,(uno r _ _).mpr b⟩
  · exact right_at (left_at ⟨(mid r).mpr u,(uno r _ _).mpr b⟩)
  · exact right_at (right_at (left_at ⟨(last r).mpr u,(uno r _ _).mpr b⟩))
  exact right_at (right_at (right_at
    ((witness_iff A e l hx hd).mpr (fun v m => ⟨v,le_rfl,y,t,b.down m⟩))))

end Singular.Signal.Literal
end
