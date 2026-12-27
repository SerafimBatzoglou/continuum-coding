import SingularConeRead
import SingularValid
noncomputable section
open scoped Flypitch bSet
namespace Singular.Recipe
open Continuum SmallName Internal Language Value Cardinal Godel SingularProduct Read BoolSet
open Language.Matrix (add add_none add_some)
open SmallName.Compiled (t_and t_mem t_neg)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p : P}
  {U A c B D : Z} {T : Trees}

theorem fields (tr : U.IsTransitive) (m : pr B D ∈ U) : B ∈ U ∧ D ∈ U := by
  have h : ({B,D} : Z) ∈ U := tr _ m (by simp [pr,ZFSet.pair])
  exact ⟨tr _ h (by simp),tr _ h (by simp)⟩

def Fires (A B D : Z) := (∃ x ∈ B, x ∈ A) ∨ ∃ y ∈ D, y ∉ A
def Active (A c : Z) := ∀ B D, pr B D ∈ c → Fires A B D

def fireM (a b d : α) := (Language.Matrix.ex b (.mem none (some a))).or
    (Language.Matrix.ex d (.neg (.mem none (some a))))
def activeM (u a c : α) := Language.Matrix.all u (.all (some u)
  ((Language.Matrix.link (some (some c)) (some none) none).imp
    (fireM (some (some a)) (some none) none)))

theorem activeEval (u a t : α) (v : α → Z) (tr : (v u).IsTransitive) (m : v t ∈ v u) :
    (activeM u a t).eval belongs v ↔ Active (v a) (v t) := by
  simp only [activeM,fireM,Language.Matrix.eval_all,Language.Matrix.eval_imp,
    Language.Matrix.eval_link,Language.Matrix.eval_or,Language.Matrix.eval_ex,
    Language.Matrix.eval_neg,Language.Matrix.eval_mem,add_none,add_some,link_iff,belongs]
  exact ⟨fun h _ _ e => h _ (fields tr (tr _ m e)).1 _ (fields tr (tr _ m e)).2 e,
    fun h _ _ _ _ => h _ _⟩

theorem allName (a : α) (f : Language.Matrix (Option α)) (v : α → Obj P)
    (e : v a = name P U) :
    truth (.all a f) v = ⨅ x : ↥U, truth f (add v (name P x.val)) := by
  rw [truth_all_family _ _ _ _ (e.trans (name_def U))]
  exact (Height.enum U).surjective.iInf_comp (fun x : ↥U => truth f (add v (name P x.val)))

theorem exName (a : α) (f : Language.Matrix (Option α)) (v : α → Obj P)
    (e : v a = name P U) :
    truth (Language.Matrix.ex a f) v = ⨆ x : ↥U, truth f (add v (name P x.val)) := by
  rw [Language.Matrix.ex,t_neg,allName _ _ _ e,compl_iInf]
  simp only [t_neg,compl_compl]

theorem linkName (t b d : α) (v : α → Obj P) (ht : v t = name P c)
    (hb : v b = name P B) (hd : v d = name P D) (p : P) :
    (truth (Language.Matrix.link t b d) v).atCond p ↔ pr B D ∈ c := by
  rw [truth_link,ht,hb,hd]
  let F : Language.Matrix Slot := Language.Matrix.link .k .b .x
  have h := bounded F (slots c B D D) p
  unfold F at h
  rw [truth_link,Language.Matrix.eval_link] at h
  exact h.trans (link_iff _ _ _)

def fires (a : Obj P) (B D : Z) := (⨆ i : ↥B, name P i.val ∈ᴮ a) ⊔
  ⨆ i : ↥D, (name P i.val ∈ᴮ a)ᶜ

theorem fireVal (a b d : α) (v : α → Obj P) (hb : v b = name P B)
    (hd : v d = name P D) : truth (fireM a b d) v = fires (v a) B D := by
  rw [fireM,truth_or,exName _ _ _ hb,exName _ _ _ hd]
  simp only [t_mem,t_neg,add_none,add_some,fires]

theorem activeAt (u a t : α) (v : α → Obj P) (hu : v u = name P U)
    (ht : v t = name P c) (tr : U.IsTransitive) (m : c ∈ U) (p : P) :
    (truth (activeM u a t) v).atCond p ↔ ∀ B D, pr B D ∈ c → (fires (v a) B D).atCond p := by
  rw [activeM,allName _ _ _ hu,all_at]
  have eq (i : ↥U) : add v (name P i.val) (some u) = name P U := hu
  have first (i j : ↥U) (q : P) := linkName (some (some t)) (some none) none
    (add (add v (name P i.val)) (name P j.val)) (c := c) (B := i.val) (D := j.val) ht rfl rfl q
  have second (i j : ↥U) := fireVal (some (some a)) (some none) none
    (add (add v (name P i.val)) (name P j.val)) (B := i.val) (D := j.val) rfl rfl
  simp only [allName _ _ _ (eq _),all_at,truth_imp,imp_at,first,second,add_some]
  constructor
  · intro h b d l
    obtain ⟨i,j⟩ := fields tr (tr _ m l)
    exact h ⟨b,i⟩ ⟨d,j⟩ p le_rfl l
  · intro h i j q l e
    exact Value.down _ l (h _ _ e)

end Singular.Recipe
end
