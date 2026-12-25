import Continuum.CompatibleDecisions

/-! # Writing the free pattern while retaining all selected color cones -/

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

open Iteration.Prescribe.Whole
open Continuum.Preparation.Colors (Slots support finite Trace trace small uniform left_pre right_pre)
variable {S : Type} {y : I → Set S} {o : Set S}

open Tags Presentation
variable {B : Type} [Countable B] {j : Mu}

def Padded (b : (A Data)) (v : B → Vertices) (ν : Mu) :=
  (∀ x ∈ b.dom, x.2 < ν) ∧ ∀ l δ, δ < ν → (v l,δ) ∈ b.dom

theorem pad (b : (A Data)) (v : B → Vertices) :
    ∃ ν, ∃ c ≤ b, Padded c v ν := by
  obtain ⟨ν,h⟩ := b.bounded
  exact ⟨ν,A.pad b v ν h⟩

theorem groups {b : Slots j → (A Data)} {v : Slots j → B → Vertices}
    (inj : ∀ i, Injective (v i)) (sep : ∀ i k, i ≠ k → ∀ l m, v i l ≠ v k m)
    (pair : ∀ i k, Compatible (b i) (b k)) {ν : Mu} (pad : ∀ i, Padded (b i) (v i) ν)
    (same : ∀ i k l δ, δ < ν → (b i).val (v i l,δ) = (b k).val (v k l,δ))
    {tag : B → Mu} (miss : ∀ l, j ≠ tag l) :
    ∃ r : (A Data), (∀ i, r ≤ b i) ∧ ∀ z, r.Matches (uncurry z) →
      ∀ a a₁ e, Presentation.K (rep j) a a₁ e → ∀ n m k l,
        Free (G (tag l)) z (v (a,n) l) (v (a₁,m) l) (v (e,k) l) := by
  obtain ⟨s,low,dom⟩ := A.amalgamate b pair
  let f (x : Slots j × B) := (v x.1 x.2,ν)
  have finj : Injective f := by
    rintro ⟨i,l⟩ ⟨k,m⟩ e
    have g : v i l = v k m := congrArg Prod.fst e
    by_cases h : i = k
    · subst k
      rw [inj _ g]
    · exact (sep _ _ h _ _ g).elim
  have new (x) : f x ∉ s.dom := by
    rw [dom]
    intro h
    obtain ⟨i,m⟩ := mem_iUnion.mp h
    exact (lt_irrefl ν) ((pad i).1 _ m)
  let w := extend f (fun x => Tags.label j x.1.1) s.val
  let r := A.make _ (s.small.union (countable_range f)) w
  have le : r ≤ s := by
    apply A.make_le subset_union_left
    intro x hx
    apply extend_apply'
    rintro ⟨a,rfl⟩
    exact new a hx
  refine ⟨r,fun i => le.trans (low i),?_⟩
  intro z hz a a₁ e edge n m k l
  have eq (i o : Slots j) (δ) (lt : δ < ν) : z (v i l) δ = z (v o l) δ :=
    ((hz.weaken (le.trans (low i))) _ ((pad i).2 l δ lt)).trans
      ((same i o l δ lt).trans ((hz.weaken (le.trans (low o))) _ ((pad o).2 l δ lt)).symm)
  have read (i : Slots j) : z (v i l) ν = Tags.label j i.1 := by
    have seen : f (i,l) ∈ r.dom := Or.inr (mem_range_self _)
    have hm : r.Matches w := A.matches_make
    exact (hz _ seen).trans ((hm _ seen).symm.trans
      (finj.extend_apply (fun x => Tags.label j x.1.1) s.val (i,l)))
  exact ⟨ν,fun δ lt => ⟨eq _ _ δ lt,eq _ _ δ lt⟩,j,miss l,a,a₁,e,
    read (a,n),read (a₁,m),read (e,k),edge⟩

theorem split_groups {a : I → Order P Data} {p : Order P Data} (h : Rich y idx a o p)
    (A : Wide P) (cl : NoLists P)

    (sm : ∀ i, #(y i) < ℵ₁) (u : I → Raw Vertices X Y)
    {v : I → B → Vertices} (inj : ∀ i, Injective (v i))
    (sep : ∀ i k, y i ∩ y k ⊆ o → ∀ l m, v i l ≠ v k m)
    {tag : B → Mu} (miss : ∀ l, j ≠ tag l) :
    ∃ (g : Slots j → I) (t : Order P Data), Injective (idx ∘ g) ∧ Apart y o g ∧
      (∀ i, (cone (a (g i))).atCond t) ∧ (∃ base, Whole.uniform (u ∘ g) base) ∧
      ∀ z, ((array P).proj t).Matches (uncurry z) →
      ∀ i i₁ i₂, Presentation.K (rep j) i i₁ i₂ → ∀ n m k l,
        Free (G (tag l)) z (v (g (i,n)) l) (v (g (i₁,m)) l) (v (g (i₂,k)) l) := by
  choose δ b le fill using fun i => pad ((a i).2) (v i)
  obtain ⟨q,d,K,f,ν,h₁,e⟩ := (h.project (ranked P Data).toProjection).chooseKey A δ mu_le
  have filled (i) : Padded (b (f i)) (v (f i)) ν := (e i).1 ▸ fill _
  let key i (x : B × Iio ν) := (b (f i)).val (v (f i) x.1,x.2.val)
  let _ : Countable (Iio ν) := mu_initial ν
  obtain ⟨s,z,N,m,x,h₂,eq⟩ := h₁.chooseKey A key (small_maps _)
  let e' := m.trans f
  let _ : Nonempty (Slots j) := ⟨Hub.c,0⟩
  obtain ⟨r,k,g,ig,apart,below,w,pair⟩ := choose (J := Slots j) h₂ A cl
    (fun _ => sm _) (u ∘ e') (b ∘ e')
  let F := e' ∘ g
  have free : Apart y o F := apart
  obtain ⟨c,cb,yes⟩ := groups (v := v ∘ F) (b := b ∘ F)
    (fun _ => inj _) (fun i k n => sep _ _ (free i k n)) pair
    (fun _ => filled _) (fun i k l δ lt =>
      congrFun ((eq (g i)).1.trans (eq (g k)).1.symm) (l,⟨δ,lt⟩)) miss
  obtain ⟨bnd,upper⟩ := (height_reg 0).strict_bound
    (mk_le_aleph0.trans_lt (height_reg 0).unct) (fun i => (ranked P Data).rank (a (F i)))
  let t : Order P Data := ((r,OrderDual.toDual bnd),c)
  refine ⟨F,t,ig,free,?_,w,yes⟩
  intro i x l
  obtain ⟨u,d,h⟩ := below i x.1.1 l.1.1
  exact ⟨((u,x.1.2),x.2),⟨⟨d,le_rfl⟩,le_rfl⟩,
    ⟨⟨h,l.1.2.trans (upper i).le⟩,l.2.trans ((cb i).trans (le _))⟩⟩

end Continuum.Preparation.Batch.Arrays
end
