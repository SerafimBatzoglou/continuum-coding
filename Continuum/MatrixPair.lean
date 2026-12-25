import Continuum.SetRelations

/-! # Pure-membership coding of ordered pairs in the Boolean interpretation -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName
open Value Language bSet

variable {P : Type} [Preorder P] [Nonempty P] {α : Type}

theorem truth_or (f g : Language.Matrix α) (v : α → Obj P) :
    truth (f.or g) v = truth f v ⊔ truth g v := by
  rw [Language.Matrix.or,truth,truth,truth,truth,compl_inf,compl_compl,compl_compl]

theorem truth_imp (f g : Language.Matrix α) (v : α → Obj P) :
    truth (f.imp g) v = (truth f v)ᶜ ⊔ truth g v := by
  rw [Language.Matrix.imp,truth,truth,truth,compl_inf,compl_compl]

theorem truth_exists (a : α) (f : Language.Matrix (Option α)) (v : α → Obj P) :
    truth (Language.Matrix.ex a f) v =
      ⨆ x : Obj P, x ∈ᴮ v a ⊓ truth f (Language.Matrix.add v x) := by
  rw [Language.Matrix.ex,truth,truth,compl_iInf]
  simp only [truth,imp,compl_sup,compl_compl]

theorem exact_duo (z x y d : Obj P)
    (mem : ∀ w : Obj P, (w ∈ᴮ d) = (w =ᴮ x ⊔ w =ᴮ y)) :
    x ∈ᴮ z ⊓ (y ∈ᴮ z ⊓ ⨅ w : Obj P, (w ∈ᴮ z)ᶜ ⊔ (w =ᴮ x ⊔ w =ᴮ y)) = z =ᴮ d := by
  apply Value.ext
  intro p
  constructor
  · rintro ⟨hx,hy,h⟩
    rw [bv_eq_unfold',inf_at]
    constructor
    · simp only [imp,mem]; exact h
    · apply (all_at ..).mpr
      intro w
      apply (imp_at ..).mpr
      intro q l u
      rw [mem] at u
      apply Value.regular
      intro r k
      obtain ⟨s,t,e⟩ := u r k
      have sp := t.trans (k.trans l)
      refine ⟨s,t,?_⟩
      rcases e with e|e
      · exact mem_subst (eq_flip e) (eq_refl _ _) (Value.down _ sp hx)
      · exact mem_subst (eq_flip e) (eq_refl _ _) (Value.down _ sp hy)
  · intro h
    have left : (x ∈ᴮ d).atCond p := by rw [mem,bv_eq_refl,top_sup_eq]; trivial
    have right : (y ∈ᴮ d).atCond p := by rw [mem,bv_eq_refl,sup_top_eq]; trivial
    refine ⟨mem_subst (eq_refl _ _) (eq_flip h) left,mem_subst (eq_refl _ _) (eq_flip h) right,?_⟩
    apply (all_at ..).mpr
    intro w
    rw [← mem]
    exact (imp_at ..).mpr fun _ l => mem_subst (eq_refl _ _) (Value.down _ l h)

theorem mem_bot (w : Obj P) : (w ∈ᴮ (∅ : Obj P)) = ⊥ :=
  bot_unique (bot_of_mem_empty le_rfl)

theorem mem_two (x y w : Obj P) : (w ∈ᴮ ({x,y} : Obj P)) = (w =ᴮ x ⊔ w =ᴮ y) := by
  rw [mem_insert1,mem_singleton_bSet,mem_bot,sup_bot_eq]

theorem mem_one (x w : Obj P) : (w ∈ᴮ ({x} : Obj P)) = (w =ᴮ x ⊔ w =ᴮ x) := by
  rw [mem_singleton_bSet,mem_bot,sup_bot_eq,sup_idem]

theorem truth_duo (v : α → Obj P) (z x y : α) (d : Obj P)
    (m : ∀ w : Obj P, (w ∈ᴮ d) = (w =ᴮ v x ⊔ w =ᴮ v y)) :
    truth (Language.Matrix.duo z x y) v = v z =ᴮ d := by
  rw [Language.Matrix.duo,truth,truth,truth,truth,truth]
  simp only [truth_or,truth,Language.Matrix.add,imp]
  exact exact_duo _ _ _ _ m

theorem exists_equal (x d : Obj P) :
    (⨆ w : Obj P, w ∈ᴮ x ⊓ w =ᴮ d) = d ∈ᴮ x := by
  refine le_antisymm (iSup_le fun w p h => mem_subst h.2 (eq_refl _ _) h.1)
    (le_iSup_of_le d ?_)
  rw [bv_eq_refl,inf_top_eq]

theorem truth_pair (v : α → Obj P) (z x y : α) :
    truth (Language.Matrix.pair z x y) v = v z =ᴮ bSet.pair (v x) (v y) := by
  let d : Obj P := {v x}
  let t : Obj P := {v x,v y}
  have one (w : Obj P) : truth (Language.Matrix.duo none (some x) (some x))
      (Language.Matrix.add v w) = w =ᴮ d :=
    truth_duo _ _ _ _ _ (mem_one _)
  have two (w : Obj P) : truth (Language.Matrix.duo none (some x) (some y))
      (Language.Matrix.add v w) = w =ᴮ t :=
    truth_duo _ _ _ _ _ (mem_two _ _)
  unfold Language.Matrix.pair
  rw [truth,truth_exists,truth,truth_exists,truth]
  simp only [truth_or,one,two,exists_equal,imp]
  exact exact_duo _ d t _ (mem_two _ _)

theorem truth_link (v : α → Obj P) (f x y : α) :
    truth (Language.Matrix.link f x y) v = bSet.pair (v x) (v y) ∈ᴮ v f := by
  rw [Language.Matrix.link,truth_exists]
  simp only [truth_pair,Language.Matrix.add,exists_equal]

end Continuum.SmallName
end
