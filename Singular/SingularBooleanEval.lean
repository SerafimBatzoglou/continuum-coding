import SingularPairRead
noncomputable section
open scoped Flypitch bSet
namespace Singular.Recipe
open Continuum SmallName Internal Language Value Cardinal Godel SingularProduct BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem)
variable {T : Trees} [Nonempty (Visible T)] {I α : Type} {U : Z} {p : Visible T}

theorem atLink (u a d f r x : α) (v : α → Obj (Visible T)) (g : I → Name T)
    (tr : U.IsTransitive) (hu : v u = name _ U) (ha : v a = record T)
    (hd : v d = objects g) (hf : v f = relation g) (sub : ∀ i, children g (g i))
    (s : Z) (hr : v r = name _ s) (m : s ∈ U)
    (hit : (bSet.pair (v r) (v x) ∈ᴮ v f).atCond p) :
    (truth (matchM u a d f r x) v).atCond p := by
  rw [hr,hf,relation,family_mem] at hit
  apply Value.regular
  intro q l
  obtain ⟨t,k,i,j⟩ := hit q l
  obtain ⟨e,h⟩ := SmallName.pair_eq j
  have b := BoolSet.inj e
  subst s
  refine ⟨t,k,?_⟩
  rw [matchM,t_and,inf_at]
  exact ⟨forwardAt _ _ _ _ _ _ v g tr hu ha hd hf _ (sub i) hr h,
    backAt _ _ _ _ _ _ v g tr hu ha hd hf _ (sub i) hr m h⟩

theorem everyAt (u a d f : α) (v : α → Obj (Visible T)) (g : I → Name T)
    (tr : U.IsTransitive) (hu : v u = name _ U) (ha : v a = record T)
    (hd : v d = objects g) (hf : v f = relation g) (sub : ∀ i, children g (g i))
    (p : Visible T) : (truth (everyM u a d f) v).atCond p := by
  rw [everyM,allName _ _ _ hu,all_at]
  rintro ⟨s,m⟩
  rw [truth,all_at]
  intro y
  apply (imp_at ..).mpr
  intro q _ _
  rw [truth_imp,truth_link,imp_at]
  intro t _ h
  let w := add (add v (name (Visible T) s)) y
  let k : α → Option (Option α) := fun j => some (some j)
  exact atLink (k u) (k a) (k d) (k f) (some none) none w g tr hu ha hd hf sub s rfl m h

theorem transAt {P : Type} [Preorder P] [Nonempty P] (u : α) (v : α → Obj P)
    (hu : v u = name _ U) (tr : U.IsTransitive) (p : P) :
    (truth (Language.Matrix.trans u) v).atCond p := by
  rw [truth_trans,hu]
  have e := bounded (Language.Matrix.trans ()) (fun _ => U) p
  rw [truth_trans,Language.Matrix.eval_trans] at e
  exact e.mpr (fun _ m _ k => tr _ m k)

theorem evalAt (a r x u d f : α) (v : α → Obj (Visible T)) (g : I → Name T)
    (tr : U.IsTransitive) (hu : v u = name _ U) (ha : v a = record T)
    (hd : v d = objects g) (hf : v f = relation g) (sub : ∀ i, children g (g i))
    (i : I) (m : translate (g i) ∈ U) (hr : v r = name _ (translate (g i)))
    (hx : v x = (g i).interpretation) (p : Visible T) :
    (truth (evalM a r x u d f) v).atCond p := by
  simp only [evalM,t_and,t_mem,truth_link,inf_at,hr,hx,hu,hd,hf]
  exact ⟨transAt _ _ hu tr p,inside m p,(entries g i p).1,(entries g i p).2,
    everyAt _ _ _ _ _ g tr hu ha hd hf sub p⟩

end Singular.Recipe
end
