import Continuum.RowTags

/-! # The two ideal predicates under cardinal preservation and an antichain bound -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open Iteration.Final Tower.Eval BooleanTest.Game

variable {P : Type} [Preorder P] [Nonempty P] {p q : P} {m n : ℕ}
    {F : Language.Matrix (Params m)}
open Language.Matrix (add)
variable {α : Type} {v : α → Obj P} {a : Fin (m+1) → α} {b : Fin m → α}

variable {x y : Obj P} {D : Obj P → Value P}

def query (m : ℕ) (x : Obj P) (φ : Existential Bool) (D : Obj P → Value P) :=
  existsIn (Ideal.inputs (topSet P m) x) φ D

theorem query_subst {φ : Existential Bool} (e : (x =ᴮ y).atCond p)
    (h : (query m x φ D).atCond p) : (query m y φ D).atCond p := by
  rw [query,existsIn,some_at] at h ⊢
  intro q l
  obtain ⟨r,k,t,a,g⟩ := h q l
  refine ⟨r,k,t,a,truth_subst _ g ?_⟩
  rintro (_|(_|_))
  · exact eq_refl _ _
  · exact eq_refl _ _
  · exact Value.down _ (k.trans l) e

theorem tag_sub (lev : FiniteLevels P) (cap : Collects (base m) P) {s : Bool} (h : (query m x (Ideal.tagged F s) D).atCond p) :
    (x ⊆ᴮ topSet P m).atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨r,k,bag,_,g⟩ := (some_at ..).mp h q l
  obtain ⟨v,u,t,a⟩ := read_vec _ (tagBody F s) g r le_rfl
  rw [tag_body (F := F) s x bag t] at a
  obtain ⟨o,j,_,_,_,_,_,b⟩ := lookup_sound lev cap a.2 v le_rfl
  exact ⟨o,j.trans (u.trans k),b.2.1⟩

def stat (m : ℕ) (x : Obj P) := Tower.Full.stationary ((Tower.Full.points P m).trace x)

theorem Responds.query_tag (h : Responds F p) (lev : FiniteLevels P) (cap : Collects (base m) P)
    (admits : ∀ y, Packed (base m) y → D y = ⊤) (l : q ≤ p) (s : Bool) (x : Obj P) :
    (query m x (Ideal.tagged F s) D).atCond q ↔
    (x ⊆ᴮ topSet P m ⊓ sign s (stat m x)).atCond q := by
  let X := (Tower.Full.points P m).trace x
  have t : (query m (write X).val (Ideal.tagged F s) D).atCond q ↔
      (sign s (stat m x)).atCond q := by
    rw [query,tag_value lev cap s (write X) D admits,h.tags l s (write X),
      inf_at,and_iff_right (write_sub _ _),subsetRead,write,Coordinates.trace_write]
    rfl
  constructor
  · intro a
    have g := tag_sub lev cap a
    exact ⟨g,t.mp (query_subst (local_set g) a)⟩
  · intro a
    exact query_subst (eq_flip (local_set a.1)) (t.mpr a.2)

theorem no_query (F : Language.Matrix (Params m))
    (admits : ∀ y, Packed (base m) y → D y = ⊤) (x : Obj P) :
    query m x (Ideal.no F) D =
      (x ⊆ᴮ topSet P m)ᶜ ⊔ query m x (Ideal.tagged F true) D := by
  let w := levels P m 0
  have dw : D w = ⊤ := admits _ (levels_small _)
  have full : (⨆ w, D w) = ⊤ := top_unique (le_iSup_of_le w dw.ge)
  unfold query existsIn
  simp only [Ideal.no,truth_or,Compiled.t_neg,truth_sub,Language.Matrix.add_some,
    inf_sup_left,iSup_sup_eq,← iSup_inf_eq,full,top_inf_eq]
  rfl



def nonstationary (m : ℕ) (x : Obj P) := x ⊆ᴮ topSet P m ⊓ (stat m x)ᶜ

theorem Responds.delta_one (h : Responds F p) (lev : FiniteLevels P) (cap : Collects (base m) P)
    (admits : ∀ y, Packed (base m) y → D y = ⊤) (l : q ≤ p) (x : Obj P) :
    ((query m x (Ideal.yes F) D).atCond q ↔ (nonstationary m x).atCond q) ∧
    ((query m x (Ideal.no F) D).atCond q ↔ ((nonstationary m x)ᶜ).atCond q) := by
  refine ⟨h.query_tag lev cap admits l false x,?_⟩
  rw [no_query _ admits,imp_at,nonstationary,compl_inf,compl_compl,imp_at]
  constructor
  · intro g r k t
    exact ((h.query_tag lev cap admits (k.trans l) true x).mp (g r k t)).2
  · intro g r k t
    exact (h.query_tag lev cap admits (k.trans l) true x).mpr ⟨t,g r k t⟩

theorem forced_ideal (lev : FiniteLevels P) (cap : Collects (base m) P) (h : forcedAt p (overH m (sentence F)))
    (l : q ≤ p) (x : Obj P) :
    ((existsIn (Ideal.inputs (topSet P m) x) (Ideal.yes F) (hereditary (base (m+1)))).atCond q ↔
      (nonstationary m x).atCond q) ∧
    ((existsIn (Ideal.inputs (topSet P m) x) (Ideal.no F) (hereditary (base (m+1)))).atCond q ↔
      ((nonstationary m x)ᶜ).atCond q) :=
  (responds_of_levels lev cap h).delta_one lev cap
    (admits_packed (aleph0_le_aleph _) cap (FiniteHeight.strict (Nat.lt_succ_self m))) l x

theorem sigma_ideal_of_levels (lev : FiniteLevels P) (cap : Collects (base (n+1)) P) (height : 3 ≤ n+2)
    (h : forcedAt p (overH (n+1) (Unified.sigma (n+2) height))) (l : q ≤ p) (x : Obj P) :
    let F := Tower.Syntax.matrix (n := n) (by omega)
    ((existsIn (Ideal.inputs (topSet P (n+1)) x) (Ideal.yes F)
        (hereditary (base (n+2)))).atCond q ↔ (nonstationary (n+1) x).atCond q) ∧
    ((existsIn (Ideal.inputs (topSet P (n+1)) x) (Ideal.no F)
        (hereditary (base (n+2)))).atCond q ↔ ((nonstationary (n+1) x)ᶜ).atCond q) :=
  forced_ideal lev cap h l x

theorem sigma_ideal (ccc : CCC P) (height : 3 ≤ n+2)
    (h : forcedAt p (overH (n+1) (Unified.sigma (n+2) height))) (l : q ≤ p) (x : Obj P) :
    let F := Tower.Syntax.matrix (n := n) (by omega)
    ((existsIn (Ideal.inputs (topSet P (n+1)) x) (Ideal.yes F)
        (hereditary (base (n+2)))).atCond q ↔ (nonstationary (n+1) x).atCond q) ∧
    ((existsIn (Ideal.inputs (topSet P (n+1)) x) (Ideal.no F)
        (hereditary (base (n+2)))).atCond q ↔ ((nonstationary (n+1) x)ᶜ).atCond q) :=
  sigma_ideal_of_levels (finite_ccc ccc) (ccc.collects (aleph0_le_aleph _)) height h l x

end Continuum.FiniteHeight.Template.Boolean
end
