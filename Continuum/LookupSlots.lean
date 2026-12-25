import Continuum.SoleBounds
import Continuum.Ideal

/-! # Reading the three tuples from an arbitrary lookup witness -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open Iteration.Final Tower.Eval BooleanTest.Game

variable {P : Type} [Preorder P] [Nonempty P] {p q : P} {m n : ℕ}
    {F : Language.Matrix (Params m)}
open Language.Matrix (add)
variable {α : Type} {v : α → Obj P} {a : Fin (m+1) → α} {b : Fin m → α}

theorem read_vec (c : α) (f : Language.Matrix (α ⊕ Fin n))
    (h : (truth (Language.Matrix.vec c f) v).atCond p) :
    dense p fun r => ∃ t : Fin n → Obj P, (truth f (Sum.elim v t)).atCond r := by
  induction n generalizing p α with
  | zero =>
    rw [Language.Matrix.vec,truth_rename] at h
    have e : v ∘ Sum.elim id (Fin.elim0 : Fin 0 → α) = Sum.elim v Fin.elim0 := by
      funext j
      rcases j with i|i
      · rfl
      · exact i.elim0
    rw [e] at h
    exact fun q l => ⟨q,le_rfl,_,Value.down _ l h⟩
  | succ n ih =>
    rw [Language.Matrix.vec,truth_exists,some_at] at h
    intro q l
    obtain ⟨r,k,x,_,g⟩ := h q l
    obtain ⟨s,u,t,d⟩ := ih _ _ g r le_rfl
    rw [truth_rename] at d
    have e : Sum.elim (add v x) t ∘ Language.Matrix.shiftVec = Sum.elim v (Fin.cons x t) := by
      funext j
      rcases j with i|i
      · rfl
      · cases i using Fin.cases <;> rfl
    rw [e] at d
    exact ⟨s,u.trans k,_,d⟩

def lookupEnv (k i x d bag : Obj P) (a : Fin (m+1) → Obj P) (b : Fin m → Obj P)
    (t : Fin 3 → Obj P) : Lookup.Slots m → Obj P :=
  Sum.elim (Sum.elim (Sum.elim (add (Lookup.params k i x d) bag) a) b) t

abbrev cardLoc (m : ℕ) (i : Fin (m+1)) : Lookup.Slots m := .inl (.inl (.inr i))
abbrev listLoc (m : ℕ) (i : Fin m) : Lookup.Slots m := .inl (.inr i)
abbrev argLoc (m : ℕ) (i : Lookup.Slot) : Lookup.Slots m := .inl (.inl (.inl (some i)))

def rawGraph (F : Language.Matrix (Params m)) :=
  Template.graph F (cardLoc m) (argLoc m .b) (argLoc m .x) (argLoc m .d) (.inr 0)

theorem raw_at (F : Language.Matrix (Params m)) (i x d bag : Obj P)
    (a : Fin (m+1) → Obj P) (b : Fin m → Obj P) (t : Fin 3 → Obj P) (p : P) :
    let v := lookupEnv (topSet P m) i x d bag a b t
    (truth (Lookup.raw F) v).atCond p ↔
      (truth (FiniteHeight.check (cardLoc m) (listLoc m)) v).atCond p ∧
      (a (Fin.last m) =ᴮ topSet P m).atCond p ∧ TransitiveAt (t 1) p ∧
      CoveredAt (base m) (t 1) (t 2) p ∧ (i ∈ᴮ t 1).atCond p ∧ (x ∈ᴮ t 1).atCond p ∧
      (d ∈ᴮ t 1).atCond p ∧ (t 0 ∈ᴮ t 1).atCond p ∧ (truth (rawGraph F) v).atCond p := by
  dsimp only
  rw [← transitive_iff,← cover_iff]
  simp only [Lookup.raw,Compiled.t_and,Compiled.t_mem,Compiled.t_eq,truth_trans,truth_inj,
    inf_at]
  rfl



theorem read_cover (cap : Collects (base m) P) {z f x : Obj P} (tr : TransitiveAt z p)
    (cov : CoveredAt (base m) z f p) (mem : (x ∈ᴮ z).atCond p) :
    dense p fun r => ∃ a : Entry m P, (x =ᴮ a.val).atCond r := by
  have t : (x ∈ᴮ domain (base m) P).atCond p := by
    rw [domain_characterization (aleph0_le_aleph _) cap]
    intro q l
    exact ⟨q,le_rfl,z,f,Value.down _ l mem,
      (transitive_iff ..).mp (Value.down _ l ((transitive_iff ..).mpr tr)),
      (cover_iff ..).mp (Value.down _ l ((cover_iff ..).mpr cov))⟩
  intro q l
  obtain ⟨r,k,w,s,e⟩ := small_local (aleph0_le_aleph _) t q l
  exact ⟨r,k,⟨w,s⟩,e⟩

theorem lookup_sound (lev : FiniteLevels P) (cap : Collects (base m) P) {i x d bag : Obj P}
    (h : (truth (Lookup.formula F).check (add (Lookup.params (topSet P m) i x d) bag)).atCond p) :
    dense p fun r => ∃ j e w : Entry m P, (i =ᴮ j.val).atCond r ∧ (d =ᴮ e.val).atCond r ∧
      (rowValue F j.val x e.val w.val).atCond r := by
  intro q l
  obtain ⟨r,k,a,g⟩ := read_vec _ _ h q l
  obtain ⟨s,u,b,c⟩ := read_vec _ _ g r le_rfl
  obtain ⟨o,y,t,z⟩ := read_vec _ _ c s le_rfl
  obtain ⟨ok,last,tr,cov,hi,_,hd,hw,graph⟩ := (raw_at F i x d bag a b t o).mp z
  have levelsEq := sole_value lev cap ok last
  obtain ⟨v,f,j,ej⟩ := read_cover cap tr cov hi o le_rfl
  obtain ⟨w,bw,e,ee⟩ := read_cover cap tr cov hd v f
  obtain ⟨p',bp,Z,eZ⟩ := read_cover cap tr cov hw w (bw.trans f)
  let t' : Fin 3 → Obj P := ![Z.val,t 1,t 2]
  let V := lookupEnv (topSet P m) j.val x e.val bag (levels P m) b t'
  refine ⟨p',bp.trans (bw.trans (f.trans (y.trans (u.trans k)))),j,e,Z,
    Value.down _ (bp.trans bw) ej,Value.down _ bp ee,?_⟩
  have G : (truth (rawGraph F) V).atCond p' := by
    apply truth_subst _ (Value.down _ (bp.trans (bw.trans f)) graph)
    rintro ((((_|(_|_|_|_))|i)|i)|i)
    · exact eq_refl _ _
    · exact eq_refl _ _
    · exact Value.down _ (bp.trans bw) ej
    · exact eq_refl _ _
    · exact Value.down _ bp ee
    · exact Value.down _ (bp.trans (bw.trans f)) (levelsEq i)
    · exact eq_refl _ _
    · fin_cases i
      · exact eZ
      · exact eq_refl _ _
      · exact eq_refl _ _
  rw [rawGraph,graph_truth _ _ _ _ _ _ _ rfl] at G
  exact G

end Continuum.FiniteHeight.Template.Boolean
end
