import SingularLiteralMap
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

def withMap (c : Fin 3 → α) (s k L x d : α) : Existential α :=
  .ex (report (some ∘ c) (some s) (some k) (some L) (some x) (some d) none)

theorem withMap_sound (A : Listed K limit (book ch) P) (e : Params g c s k)
    (ax : a.card ≤ K) (l : w ≤ K.ord) (hx : g x = ground P a) (hd : g d = ground P w)
    (h : (eval g (withMap c s k L x d)).atCond p) :
    ∃ r ≤ p, ∃ N, Report (see A) (listed (g L)) (listed (g L) a) a w N r := by
  rw [withMap,ex_eq,some_at] at h
  obtain ⟨q,b,z,t⟩ := h p le_rfl
  obtain ⟨r,m,i⟩ := (report_iff (L := some L) (x := some x) (d := some d) (m := none)
    A (e.up z.val) ax l hx hd).mp t q le_rfl
  exact ⟨r,m.trans b,_,i⟩

theorem withMap_ok (A : Listed K limit (book ch) P) (e : Params g c s k)
    (ax : a.card ≤ K) (hx : g x = ground P a) (hd : g d = ground P (width a))
    (h : ∀ p, Report (see A) (listed (g L)) (listed (g L) a) a (width a) (mapping a) p) :
    (eval g (withMap c s k L x d)).atCond p := by
  obtain ⟨z,b⟩ := realize_map P ax
  have l : width a ≤ K.ord := ord_le_ord.mpr ax
  rw [withMap,ex_eq,some_at]
  intro q t
  refine ⟨q,le_rfl,z,?_⟩
  rw [report_iff (L := some L) (x := some x) (d := some d) (m := none)
    A (e.up z.val) ax l hx hd]
  change ∀ r ≤ q, ∃ v ≤ r, Report (see A) (listed (g L)) (listed (g L) a) a (width a)
    (relate z.val (width a) a) v
  rw [b]
  exact fun r _ => ⟨r,le_rfl,h r⟩

def locateM (c : Fin 3 → α) (s k L x : α) :=
  (branch c L x).and ((withMap c s k L x k).or
    (someIn k (withMap (some ∘ c) (some s) (some k) (some L) (some x) none)))

theorem locate_sound (A : Listed K limit (book ch) P) (e : Params g c s k)
    (ax : a.card ≤ K) (hx : g x = ground P a)
    (h : (eval g (locateM c s k L x)).atCond p) :
    Locates (see A) (listed (g L)) (listed (g L) a) a p := by
  rw [locateM,and_eq,inf_at,branch_iff A e.correct hx,or_eq] at h
  refine ⟨h.1,fun q l => ?_⟩
  obtain ⟨u,m,z|z⟩ := h.2 q l
  · obtain ⟨r,t,N,b⟩ := withMap_sound A e ax le_rfl hx e.last z
    exact ⟨r,t.trans m,_,N,b⟩
  rw [forces_some (initial (card_ord K).le) e.last] at z
  obtain ⟨v,t,i,b⟩ := z u le_rfl
  obtain ⟨r,y,N,j⟩ := withMap_sound (x := some x) (L := some L) (d := none) A
    (e.up (ground P i.val)) ax (show i.val < K.ord from i.property).le hx rfl b
  exact ⟨r,y.trans (t.trans m),_,N,j⟩

theorem locate_ok (A : Listed K limit (book ch) P) (e : Params g c s k)
    (ax : a.card ≤ K) (hx : g x = ground P a)
    (b : legal (see A) (listed (g L) a) p)
    (h : ∀ p, Report (see A) (listed (g L)) (listed (g L) a) a (width a) (mapping a) p) :
    (eval g (locateM c s k L x)).atCond p := by
  rw [locateM,and_eq,inf_at,branch_iff A e.correct hx,or_eq]
  refine ⟨b,?_⟩
  rcases (show width a ≤ K.ord from ord_le_ord.mpr ax).eq_or_lt with z|z
  · exact left_at (withMap_ok A e ax hx (e.last.trans (congrArg (ground P) z.symm)) h)
  apply right_at
  rw [forces_some (initial (card_ord K).le) e.last]
  intro q l
  exact ⟨q,le_rfl,⟨width a,z⟩,withMap_ok (L := some L) (x := some x) (d := none)
    A (e.up (ground P (width a))) ax hx rfl h⟩

end Singular.Signal.Literal
end
