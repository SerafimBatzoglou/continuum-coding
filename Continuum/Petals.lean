import Continuum.LargerSupports

/-! # Repeated thinning while keeping an unbounded set of decisions available -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value Sealing
variable {P R V I J X Y : Type} [Preorder P] [Preorder R]
    {s : I → Set V} {idx : I → Kappa} {a : I → P} {root : Set V} {p : P}

def Plenty (s : I → Set V) (idx : I → Kappa) (a : I → P) (root : Set V) (p : P) :=
  Room ℵ₁ s idx (fun i q => q ≤ a i) root p

theorem Plenty.project (h : Plenty s idx a root p) (π : Projection P R) :
    Plenty s idx (π.proj ∘ a) root (π.proj p) := by
  intro q l b U z
  obtain ⟨t,k,w⟩ := π.lift _ _ l
  obtain ⟨v,d,i,e,g,m,f⟩ := h t k b U z
  exact ⟨_,(π.mono d).trans w,i,π.mono e,g,m,f⟩

theorem Plenty.chooseKey (h : Plenty s idx a root p) (A : Arithmetic ℵ₁ (ℵ_ 2))
    (f : Factors (ℵ_ 2) P) (key : I → X) (small : #X ≤ ℵ₁) :
    ∃ q ≤ p, ∃ (J : Type) (e : J ↪ I) (x : X),
      Plenty (s ∘ e) (idx ∘ e) (a ∘ e) root q ∧
        ∀ j, key (e j) = x ∧ root ⊆ s (e j) := by
  obtain ⟨q,l,x,r⟩ := Room.refine h A f (fun _ _ _ k u => k.trans u) key small
  let T := {i | key i = x ∧ root ⊆ s i}
  refine ⟨q,l,T,Function.Embedding.subtype _,x,?_,fun j => j.property⟩
  intro o k b U z
  obtain ⟨t,d,i,⟨g,w⟩,v,u,y⟩ := r o k b U z
  exact ⟨t,d,⟨i,w,u⟩,g,v,u,y⟩

theorem Plenty.restrict (h : Plenty s idx a root p) (T : I → Prop)
    (inc : ∀ i, root ⊆ s i → T i) :
    Plenty (fun i : Subtype T => s i.val) (fun i => idx i.val) (fun i => a i.val) root p := by
  intro t k b U z
  obtain ⟨q,l,i,m,d,u,w⟩ := h t k b U z
  exact ⟨q,l,⟨i,inc i u⟩,m,d,u,w⟩

theorem Plenty.one (h : Plenty s idx a root p) : ∃ i, root ⊆ s i := by
  obtain ⟨b⟩ := Index.nonempty regular_kappa.unct.le
  obtain ⟨_,_,i,_,_,u,_⟩ := h _ le_rfl b ∅ (by simp)
  exact ⟨i,u⟩

def Apart (s : I → Set V) (root : Set V) (g : J → I) :=
  ∀ i j, i ≠ j → s (g i) ∩ s (g j) ⊆ root

theorem Apart.sub {g : J → I} (h : Apart s root g) (e : X ↪ J) :
    Apart s root (g ∘ e) := fun _ _ n => h _ _ (e.injective.ne n)

theorem Apart.map {t : I → Set X} {g : J → I} (h : Apart s root g)
    (u : X → V) (inc : ∀ i, t i ⊆ u ⁻¹' s i) :
    Apart t (u ⁻¹' root) g :=
  fun i j n _ m => h i j n ⟨inc _ m.1,inc _ m.2⟩



theorem Plenty.select [Countable J] (h : Plenty s idx a root p)
    (cl : ShortClosed ℵ₁ P) (sm : ∀ i, #(s i) < ℵ₁) :
    ∃ q ≤ p, ∃ g : J → I, Function.Injective (idx ∘ g) ∧ Apart s root g ∧ ∀ j, q ≤ a (g j) := by
  let B := {z : P × I // z.1 ≤ p ∧ z.1 ≤ a z.2}
  let next (x y : B) := y.val.1 ≤ x.val.1 ∧ idx x.val.2 < idx y.val.2 ∧
    s x.val.2 ∩ s y.val.2 ⊆ root
  have step (i : Index ℵ₀) (u : Iio i → B) :
      ∃ v : B, Antitone (fun j => (u j).val.1) → ∀ j, next (u j) v := by
    have low : ∃ r ≤ p, Antitone (fun j => (u j).val.1) → ∀ j, r ≤ (u j).val.1 := by
      by_cases d : Antitone (fun j => (u j).val.1) ∧ Nonempty (Iio i)
      · obtain ⟨r,m⟩ := Batch.shorter aleph0_lt_aleph_one.le cl i _ d.1
        obtain ⟨j⟩ := d.2
        exact ⟨r,(m j).trans (u j).property.1,fun _ => m⟩
      · exact ⟨p,le_rfl,fun b j => (d ⟨b,⟨j⟩⟩).elim⟩
    obtain ⟨r,l,e⟩ := low
    have size := (Index.small i).le.trans aleph0_lt_aleph_one.le
    obtain ⟨b,k⟩ := regular_kappa.strict_bound (size.trans_lt (Order.lt_succ _ |>.trans_eq
      Size.succ_one)) (fun j => idx (u j).val.2)
    obtain ⟨q,d,w,z,t,_,m⟩ := h r l b (⋃ j, s (u j).val.2)
      (Delta.union_bound aleph0_lt_aleph_one.le size fun _ => (sm _).le)
    exact ⟨⟨(q,w),d.trans l,z⟩,fun dec j => ⟨d.trans (e dec j),(k j).trans_le t,
      fun _ o => m ⟨o.2,mem_iUnion.mpr ⟨j,o.1⟩⟩⟩⟩
  choose f good using step
  let F := wellFounded_lt.fix (C := fun _ : Index ℵ₀ => B)
    (fun i g => f i (fun j => g j.val j.property))
  have eq (i) : F i = f i (fun j => F j.val) := WellFounded.fix_eq _ _ _
  have earlier (i) : ∀ j < i, next (F j) (F i) := by
    induction i using WellFounded.induction (wellFounded_lt (α := Index ℵ₀)) with
    | h i ih =>
      intro j l
      rw [eq i]
      apply good i (fun t => F t.val) _ ⟨j,l⟩
      intro x y m
      rcases m.eq_or_lt with rfl|lt
      · exact le_rfl
      · exact (ih y.val y.property x.val lt).1
  have d : Antitone (fun i => (F i).val.1) := by
    intro x y m
    exact m.eq_or_lt.elim (fun e => e ▸ le_rfl) fun lt => (earlier y x lt).1
  obtain ⟨q,l⟩ := shorter_limit aleph0_lt_aleph_one cl d
  obtain ⟨e⟩ : Nonempty (J ↪ Index ℵ₀) := (le_def _ _).mp (mk_le_aleph0.trans_eq
    (mk_ord_toType _).symm)
  obtain ⟨i⟩ := Index.nonempty (show ℵ₀ ≤ ℵ₀ from le_rfl)
  have mono : StrictMono (fun j => idx (F j).val.2) := fun _ _ m => (earlier _ _ m).2.1
  refine ⟨q,(l i).trans (F i).property.1,fun j => (F (e j)).val.2,
    mono.injective.comp e.injective,?_,fun j => (l _).trans (F (e j)).property.2⟩
  intro i j ne
  rcases lt_or_gt_of_ne (e.injective.ne ne) with u|u
  · exact (earlier _ _ u).2.2
  · exact fun _ m => (earlier _ _ u).2.2 ⟨m.2,m.1⟩

end Continuum.Preparation
end
