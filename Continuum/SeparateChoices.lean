import Continuum.AdjustedDelta

/-! # Retaining the first root when color decisions enlarge the supports -/

noncomputable section
namespace Continuum.Preparation.Batch.Arrays
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Prescribe SmallName Test
open BooleanTest.Game (left_at right_at pick_at)
variable {P R V I J X Y : Type} [Preorder P] [Preorder R] {p q : P}
    {ρ : Projection R P} {m : ℕ} {L : LabelsAt P V}

open Exclusion

open Function Sealing
variable {s : I → Set V} {idx : I → Domain} {a : I → P} {root : Set V}



theorem first_card : height 1 = ℵ₁ := succ_aleph0

theorem Rich.separate (h : Rich s idx a root p) (A : Wide P) (sm : ∀ i, #(s i) < ℵ₁) :
    ∃ H : I → P → Prop, Abundant idx H p ∧
      (∀ i t, H i t → t ≤ a i ∧ root ⊆ s i) ∧
      (∀ i r t, t ≤ r → H i r → H i t) ∧
      ∀ x y t u, H x t → H y u → Compatible t u → idx x < idx y → s x ∩ s y ⊆ root := by
  obtain ⟨F,history⟩ := A.rows h (fun i => (sm i).trans_eq first_card.symm)
  have high (i : Domain) (a : (F i).row.dom) : i ≤ idx ((F i).val a) := by
    induction i using WellFounded.induction (wellFounded_lt (α := Domain)) with
    | h i ih =>
      by_contra! l
      let k := idx ((F i).val a)
      obtain ⟨b,m,c,d,e⟩ := (F k).row.pred a.val
        (((F i).row.active a).trans ((Projection.id P).mono ((F i).row.below a)))
      exact ((ih k l ⟨b,m⟩).not_gt (history k i l ⟨b,m⟩ a ⟨c,e,d⟩).1)
  let H (x : I) (t : P) := ∃ (i : Domain) (a : (F i).row.dom), t ≤ a.val ∧ (F i).val a = x
  refine ⟨H,?_,?_,?_,?_⟩
  · intro t l b
    obtain ⟨a,m,c,u,v⟩ := (F b).row.pred t l
    exact ⟨c,u,_,⟨b,⟨a,m⟩,v,rfl⟩,high _ _⟩
  · rintro _ _ ⟨i,a,d,rfl⟩
    exact ⟨d.trans ((F i).ok a),(F i).contains a⟩
  · rintro _ _ _ k ⟨i,a,d,rfl⟩
    exact ⟨i,a,k.trans d,rfl⟩
  · rintro _ _ _ _ ⟨i,a,t,rfl⟩ ⟨j,b,u,rfl⟩ ⟨v,d,e⟩ lt
    have c : Compatible a.val b.val := ⟨v,d.trans t,e.trans u⟩
    rcases lt_trichotomy i j with l|rfl|l
    · exact (history _ _ l a b c).2
    · have eq : a = b := Subtype.ext (by
        by_contra ne
        exact (F i).row.anti a.property b.property ne c)
      exact (lt.ne (congrArg (idx ∘ (F i).val) eq)).elim
    · exact (lt.asymm (history _ _ l b a ⟨v,e.trans u,d.trans t⟩).1).elim

theorem Rich.enlarge (h : Rich s idx a root p) (A : Wide P)
    (small : ∀ x, #(s x) < ℵ₁) (bigger : I → Set Y) (size : ∀ x, #(bigger x) < ℵ₁)
    (e : V → Y) (agree : ∀ x, s x = e ⁻¹' bigger x) :
    ∃ t ≤ p, ∃ U : Set Y, #U < ℵ₁ ∧ root = e ⁻¹' U ∧ Rich bigger idx a U t := by
  obtain ⟨H,ab,ok,down,apart⟩ := h.separate A small
  obtain ⟨q,l,U,sm,room⟩ := A.root_search ab (s := bigger)
    (fun i => (size i).trans_eq first_card.symm) down
  obtain ⟨i⟩ := Index.nonempty A.high.unct.le
  have z : #(∅ : Set Y) ≤ width 1 := by simp
  let _ := A.high.no_max
  obtain ⟨v,l',x,g,_,u,_⟩ := room q le_rfl i ∅ z
  obtain ⟨b',lt'⟩ := exists_gt (idx x)
  obtain ⟨w,k,y,j,o,a,_⟩ := room v l' b' ∅ z
  have cover : root ⊆ e ⁻¹' U := by
    intro d hd
    obtain ⟨v,_,y,m,_,_,a⟩ := room q le_rfl i {e d} (by
      rw [mk_singleton]; exact one_le_aleph0.trans A.inf)
    have h := (ok _ _ m).2 hd
    rw [agree] at h
    exact a ⟨h,rfl⟩
  have sub : e ⁻¹' U ⊆ root := by
    intro d hd
    apply apart _ _ _ _ g j ⟨w,k,le_rfl⟩ (lt'.trans_le o)
    rw [agree,agree]
    exact ⟨u hd,a hd⟩
  refine ⟨q,l,U,sm.trans_eq first_card,Subset.antisymm cover sub,?_⟩
  intro r k i B b
  obtain ⟨t,d,x,m,n,u,z⟩ := room r k i B b
  exact ⟨t,d,x,(ok x t m).1,n,u,z⟩



theorem Rich.select [Countable J] (h : Rich s idx a root p) (A : Wide P)
    (cl : NoLists P) (sm : ∀ i, #(s i) < ℵ₁) :
    ∃ q ≤ p, ∃ g : J → I, Injective (idx ∘ g) ∧ Apart s root g ∧
      ∀ j, (cone (a (g j))).atCond q := by
  obtain ⟨F,order⟩ := A.rows h (fun i => (sm i).trans_eq first_card.symm)
  obtain ⟨e⟩ : Nonempty (J ↪ Domain) := (le_def _ _).mp
    ((mk_le_aleph0.trans A.high.unct.le).trans_eq (mk_ord_toType _).symm)
  let Z (j : J) (r : P) := cone r ⊓ Value.const P (r ∈ (F (e j)).row.dom)
  obtain ⟨q,l,g⟩ := cl (mk_le_aleph0.trans_lt (height_reg 0).unct) Z p (by
    intro j
    apply (some_at ..).mpr
    intro r k
    obtain ⟨t,m,v,d,u⟩ := (F (e j)).row.pred r k
    exact ⟨v,d,t,fun _ w => ⟨_,le_rfl,w.trans u⟩,m⟩)
  choose z hz using g
  let w (j) : (F (e j)).row.dom := ⟨z j,(hz j).2⟩
  let f (j) := (F (e j)).val (w j)
  have earlier (i j : J) (lt : e i < e j) :
      idx (f i) < idx (f j) ∧ s (f i) ∩ s (f j) ⊆ root := by
    obtain ⟨v,k,d⟩ := (hz i).1 q le_rfl
    obtain ⟨r,m,u⟩ := (hz j).1 v k
    exact order _ _ lt (w i) (w j) ⟨r,m.trans d,u⟩
  refine ⟨q,l,f,?_,?_,fun i => cone_below ((F (e i)).ok (w i)) q (hz i).1⟩
  · intro i j eq
    rcases lt_trichotomy (e i) (e j) with t|t|t
    · exact ((earlier i j t).1.ne eq).elim
    · exact e.injective t
    exact ((earlier j i t).1.ne eq.symm).elim
  intro i j ne
  rcases lt_or_gt_of_ne (e.injective.ne ne) with t|t
  · exact (earlier i j t).2
  exact fun _ v => (earlier j i t).2 ⟨v.2,v.1⟩

end Continuum.Preparation.Batch.Arrays
end
