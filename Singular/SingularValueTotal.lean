import SingularAllGraphs
noncomputable section
open scoped Flypitch bSet
namespace Singular.Absolute
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z U : Obj P} {A B C : Z}

open Recipe SingularProduct

theorem every (u a d f : α) (v : α → Obj P) (tr : B.IsTransitive)
    (hu : v u = name P B) (hd : v d = outputs (v a) B) (hf : v f = graph (v a) B) (p : P) :
    (truth (everyM u a d f) v).atCond p := by
  rw [everyM,allName _ _ _ hu,all_at]
  rintro ⟨s,m⟩
  rw [truth,all_at]
  intro y
  apply (imp_at ..).mpr
  intro q _ _
  rw [truth_imp,imp_at,truth_link]
  intro t _ e
  simp only [add_some,add_none,hf,graph,family_mem] at e
  apply Value.regular
  intro r l
  obtain ⟨w,k,i,g⟩ := e r l
  obtain ⟨eq,h⟩ := SmallName.pair_eq g
  have j := BoolSet.inj eq
  subst s
  let v' := add (add v (name P (Height.enum B i).val)) y
  let lift := fun j : α => some (some j)
  refine ⟨w,k,?_⟩
  rw [matchM,t_and,inf_at]
  exact ⟨forward (lift u) (lift a) (lift d) (lift f) (some none) none v' tr hu hd hf rfl m h,
    backward (lift u) (lift a) (lift d) (lift f) (some none) none v' tr hu hd hf rfl m h⟩

theorem evalTotal (a r x u d f : α) (v : α → Obj P) (tr : B.IsTransitive)
    (hu : v u = name P B) (hd : v d = outputs (v a) B) (hf : v f = graph (v a) B)
    (hr : v r = name P A) (m : A ∈ B) (hx : v x = val (v a) A) (p : P) :
    (truth (evalM a r x u d f) v).atCond p := by
  simp only [evalM,t_and,t_mem,truth_link,inf_at,hr,hx,hu,hd,hf]
  exact ⟨transAt _ _ hu tr p,inside m p,(inGraph _ m p).1,(inGraph _ m p).2,
    every _ _ _ _ _ tr hu hd hf p⟩

theorem translatedEq {T : Trees} [Nonempty (Visible T)] (z : Recipe.Name T) (p : Visible T) :
    (z.interpretation =ᴮ val (record T) (translate z)).atCond p := by
  obtain ⟨I,sz,g,sub,i,rfl⟩ := descend z
  obtain ⟨U,_,tr,m⟩ := room g sz
  let v : Fin 6 → Obj (Visible T) := ![record T,name _ (translate (g i)),(g i).interpretation,
    name _ U,objects g,relation g]
  exact evalExact 0 1 2 3 4 5 v rfl (evalAt 0 1 2 3 4 5 v g tr rfl rfl rfl rfl sub i
    (m i) rfl rfl p)

end Singular.Absolute
end
