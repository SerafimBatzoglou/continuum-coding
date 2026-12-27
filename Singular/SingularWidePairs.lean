import SingularWideNames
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
theorem childAt (d f s x : α) (v : α → Obj (Stage S T σ)) (g : I → Name S T σ) (i : I)
    (hd : v d = objects g) (hf : v f = relation g) (hs : v s = name _ (translate (g i)))
    (m : ((g i).interpretation ∈ᴮ v x).atCond p) :
    (truth (childM d f s x) v).atCond p := by
  apply witnessAt _ _ _ _ m
  rw [t_and,t_mem,truth_link,inf_at,add_some,add_some,add_some,add_none,hd,hf,hs]
  exact entries g i p

theorem forwardAt (sep : Sep R) (u a d f r x : α) (v : α → Obj (Stage S T σ)) (g : I → Name S T σ)
    (tr : U.IsTransitive) (hu : v u = name _ U) (ha : v a = bookName S T σ)
    (hd : v d = objects g) (hf : v f = relation g)
    (z : Name S T σ) (sub : children g z) (hr : v r = name _ (translate z))
    (hx : (v x =ᴮ z.interpretation).atCond p) :
    (truth (forwardM u a d f r x) v).atCond p := by
  cases z with
  | node J h b y =>
    rw [forwardM,allName _ _ _ hu,all_at]
    rintro ⟨s,_⟩
    rw [allName _ _ _ (U := U) (show add v (name _ s) (some u) = _ from hu),all_at]
    rintro ⟨c,mc⟩
    let w := add (add v (name (Stage S T σ) s)) (name (Stage S T σ) c)
    rw [truth_imp,imp_at]
    intro q l e
    have m := (linkName (some (some r)) (some none) none w
      (c := translate (.node J h b y)) (B := s) (D := c) hr rfl rfl q).mp e
    obtain ⟨j,rfl,rfl⟩ := (translate_mem _ _ _ _ _).mp m
    rw [truth_imp,imp_at]
    intro t k act
    rw [conditionVal sep (some (some u)) (some (some a)) none w (b j) (U := U) hu ha rfl tr mc] at act
    obtain ⟨i,a'⟩ := sub j
    refine childAt (some (some d)) (some (some f)) (some none) (some (some x)) w g i hd hf ?_ ?_
    · rw [a']
      rfl
    · rw [a']
      have mem : ((y j).interpretation ∈ᴮ (SmallName.node J h b y).interpretation).atCond t := by
        exact entry_mem (SmallName.node J h b y).interpretation j act
      exact mem_subst (eq_refl _ _) (eq_flip (Value.down _ (k.trans l) hx)) mem

theorem sourceAt (sep : Sep R) (u a f r z : α) (v : α → Obj (Stage S T σ)) (g : I → Name S T σ)
    (tr : U.IsTransitive) (hu : v u = name _ U) (ha : v a = bookName S T σ) (hf : v f = relation g)
    (t : Z) (hr : v r = name _ t) (m : t ∈ U) (i : I) (b : Stage S T σ)
    (pair : pr (translate (g i)) (condition b) ∈ t) (on : (cone b).atCond p)
    (eq : (v z =ᴮ (g i).interpretation).atCond p) :
    (truth (sourceM u a f r z) v).atCond p := by
  obtain ⟨j,k⟩ := fields tr (tr _ m pair)
  unfold sourceM
  apply witnessAt _ _ _ (name _ (translate (g i))) (by rw [hu]; exact inside j p)
  apply witnessAt _ _ _ (name _ (condition b)) (by rw [add_some,hu]; exact inside k p)
  let w := add (add v (name (Stage S T σ) (translate (g i)))) (name (Stage S T σ) (condition b))
  rw [t_and,t_and,inf_at,inf_at]
  refine ⟨?_,?_,?_⟩
  · apply (linkName (some (some r)) (some none) none w (c := t) (B := translate (g i)) (D := condition b) hr rfl rfl p).mpr
    exact pair
  · rw [conditionVal sep (some (some u)) (some (some a)) none w b (U := U) hu ha rfl tr k]
    exact on
  · simp only [truth_link,add_some,add_none,hf]
    exact mem_subst (pair_of_eq (eq_refl _ _) (eq_flip eq)) (eq_refl _ _) (entries g i p).2

theorem backAt (sep : Sep R) (u a d f r x : α) (v : α → Obj (Stage S T σ)) (g : I → Name S T σ)
    (tr : U.IsTransitive) (hu : v u = name _ U) (ha : v a = bookName S T σ)
    (hd : v d = objects g) (hf : v f = relation g)
    (z : Name S T σ) (sub : children g z) (hr : v r = name _ (translate z))
    (m : translate z ∈ U) (hx : (v x =ᴮ z.interpretation).atCond p) :
    (truth (backM u a d f r x) v).atCond p := by
  cases z with
  | node J h b y =>
    rw [backM,truth,all_at]
    intro o
    apply (imp_at ..).mpr
    intro q l e
    have a' := mem_subst (eq_refl _ _) (Value.down _ l hx) e
    apply Value.regular
    intro s k
    obtain ⟨t,w,j,on,eq⟩ := (raw_member ..).mp a' s k
    change J at j
    change (cone (b j)).atCond t at on
    change (o =ᴮ (y j).interpretation).atCond t at eq
    obtain ⟨i,u'⟩ := sub j
    have pair : pr (translate (g i)) (condition (b j)) ∈ translate (.node J h b y) := by
      rw [u']
      exact (translate_mem ..).mpr ⟨j,rfl,rfl⟩
    rw [← u'] at eq
    refine ⟨t,w,?_⟩
    rw [t_and,t_mem,inf_at,add_some,add_none,hd]
    exact ⟨mem_subst (eq_flip eq) (eq_refl _ _) (entries g i t).1,
      sourceAt sep (some u) (some a) (some f) (some r) none (add v o) g tr hu ha hf
        _ hr m i (b j) pair on eq⟩


end Singular.Wide.Tickets
end
