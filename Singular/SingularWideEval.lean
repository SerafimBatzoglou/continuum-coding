import SingularWidePairs
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Tickets
open Continuum SmallName Internal Language Value Cardinal Godel
open SingularProduct.Moving (Tag Scale Wiring Columns Stage Book signed select Sep)
open Recipe (decision demand fires activeM activeAt unfoldFires joinEmpty joinOne joinTwo)
variable {κ : Cardinal.{0}} {S : Scale κ} {T : SingularProduct.Moving.Table κ}
    {R : Type} [Preorder R] {σ : Wiring κ R (Columns κ)}
    {α : Type} {U B D : Z}

open BoolSet Recipe Read
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem)
variable [Nonempty (Stage S T σ)] {I J : Type} {p : Stage S T σ}
theorem atLink (sep : Sep R) (u a d f r x : α) (v : α → Obj (Stage S T σ)) (g : I → Name S T σ)
    (tr : U.IsTransitive) (hu : v u = name _ U) (ha : v a = bookName S T σ)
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
  exact ⟨forwardAt sep _ _ _ _ _ _ v g tr hu ha hd hf _ (sub i) hr h,
    backAt sep _ _ _ _ _ _ v g tr hu ha hd hf _ (sub i) hr m h⟩

theorem everyAt (sep : Sep R) (u a d f : α) (v : α → Obj (Stage S T σ)) (g : I → Name S T σ)
    (tr : U.IsTransitive) (hu : v u = name _ U) (ha : v a = bookName S T σ)
    (hd : v d = objects g) (hf : v f = relation g) (sub : ∀ i, children g (g i))
    (p : Stage S T σ) : (truth (everyM u a d f) v).atCond p := by
  rw [everyM,allName _ _ _ hu,all_at]
  rintro ⟨s,m⟩
  rw [truth,all_at]
  intro y
  apply (imp_at ..).mpr
  intro q _ _
  rw [truth_imp,truth_link,imp_at]
  intro t _ h
  let w := add (add v (name (Stage S T σ) s)) y
  let k : α → Option (Option α) := fun j => some (some j)
  exact atLink sep (k u) (k a) (k d) (k f) (some none) none w g tr hu ha hd hf sub s rfl m h

theorem evalAt (sep : Sep R) (a r x u d f : α) (v : α → Obj (Stage S T σ)) (g : I → Name S T σ)
    (tr : U.IsTransitive) (hu : v u = name _ U) (ha : v a = bookName S T σ)
    (hd : v d = objects g) (hf : v f = relation g) (sub : ∀ i, children g (g i))
    (i : I) (m : translate (g i) ∈ U) (hr : v r = name _ (translate (g i)))
    (hx : v x = (g i).interpretation) (p : Stage S T σ) :
    (truth (evalM a r x u d f) v).atCond p := by
  simp only [evalM,t_and,t_mem,truth_link,inf_at,hr,hx,hu,hd,hf]
  exact ⟨transAt _ _ hu tr p,inside m p,(entries g i p).1,(entries g i p).2,
    everyAt sep _ _ _ _ _ g tr hu ha hd hf sub p⟩


end Singular.Wide.Tickets
end
