import Continuum.MatrixValues

/-! # The closed Boolean sentence and the ordinary hereditary structure -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}

open BooleanTest.Truth (join)

theorem unit_representative (x : SmallName (base m) Unit) :
    ∃ y : V m, (x.interpretation =ᴮ liftV Unit y).atCond () := by
  induction x with
  | node I k a f ih =>
    choose g h using ih
    obtain ⟨y,b⟩ := collect g k
    let t := SmallName.node I k a f
    have member (z : Obj Unit) :
        (z ∈ᴮ t.interpretation).atCond () ↔ ∃ i, (z =ᴮ (f i).interpretation).atCond () := by
      rw [raw_member]
      constructor
      · intro u
        obtain ⟨_,_,i,_,e⟩ := u () le_rfl
        exact ⟨i,e⟩
      · rintro ⟨i,e⟩ _ _
        exact ⟨(),le_rfl,i,fun _ _ => ⟨(),le_rfl,le_rfl⟩,e⟩
    refine ⟨y,?_⟩
    rw [eq_iff_subset_subset,subset_unfold',subset_unfold',inf_at,all_at,all_at]
    constructor
    · intro z
      apply (imp_at ..).mpr
      rintro _ _ u
      obtain ⟨i,e⟩ := (member z).mp u
      exact (liftV_mem z y).mpr fun _ _ =>
        ⟨(),le_rfl,g i,(b _).mpr ⟨i,rfl⟩,eq_trans e (h i)⟩
    · intro z
      apply (imp_at ..).mpr
      rintro _ _ u
      obtain ⟨_,_,v,d,e⟩ := (liftV_mem z y).mp u () le_rfl
      obtain ⟨i,rfl⟩ := (b _).mp d
      exact (member z).mpr ⟨i,eq_trans e (eq_flip (h i))⟩

theorem unit_name (y : V m) :
    ∃ t : SmallName.Tree (base m) Unit, (liftV Unit y =ᴮ t.name.interpretation).atCond () := by
  have ccc : CCC Unit := fun _ _ => Set.to_countable _
  have a := (liftV_packed (P := Unit) y).in_domain (Tower.inf _) (ccc.collects (Tower.inf _)) le_rfl ()
  obtain ⟨_,_,t,e⟩ := (family_mem ..).mp a () le_rfl
  exact ⟨t,e⟩

theorem closed_iff (m : ℕ) {U E : Type} [Fintype U] [Fintype E] (φ : PiTwo U E) :
    Fol.boolean_realize_sentence (_root_.V (Value Unit)) (overH m φ) = ⊤ ↔
    φ.holds (FiniteHeight.mem (m := m)) := by
  have ccc : CCC Unit := fun _ _ => Set.to_countable _
  rw [overH_eq ccc,SmallName.domain,relative_truth]
  constructor
  · intro h a
    choose x e using fun i => unit_name (a i)
    have t := le_cone.mp (le_top.trans h.ge : cone () ≤ _)
    obtain ⟨y,d⟩ := (join _).mp ((all_at ..).mp t x)
    choose b f using fun i => unit_representative (y i).name
    refine ⟨b,(ground_matrix _ _ ()).mp ?_⟩
    apply truth_subst _ d
    rintro (i|j)
    · exact eq_flip (e i)
    · exact f j
  · intro h
    apply top_unique
    intro p _
    cases p
    apply (all_at ..).mpr
    intro x
    choose a e using fun i => unit_representative (x i).name
    obtain ⟨b,u⟩ := h a
    choose y f using fun i => unit_name (b i)
    apply pick_at y
    apply truth_subst _ ((ground_matrix φ.body (Sum.elim a b) ()).mpr u)
    rintro (i|j)
    · exact eq_flip (e i)
    · exact f j


theorem height_iff (m : ℕ) {U E : Type} [Fintype U] [Fintype E] (φ : PiTwo U E) :
    Fol.boolean_realize_sentence (_root_.V (Value Unit)) (overH m φ) = ⊤ ↔
    φ.holds (Language.Rel (Height.At (base (m+1)))) := by
  rw [← height]
  exact closed_iff m φ

theorem closed_sigma (n : ℕ) (h : 3 ≤ n) :
    Fol.boolean_realize_sentence (_root_.V (Value Unit)) (overH (n-1) (Unified.sigma n h)) = ⊤ ↔
    (Unified.sigma n h).holds (Language.Rel (Height.At (base n))) := by
  rw [height_iff,Nat.sub_add_cancel (show 1 ≤ n by omega)]


end Continuum.FiniteHeight.Values
end
