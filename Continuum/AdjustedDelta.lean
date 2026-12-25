import Continuum.FrozenAdjustment

/-! # A common bound for the separated triples before reading any coloring -/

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

variable {D : Type} {C : Rows m P} {π : Projection P (A Data)}

open Layouts (tripleOf)
open Iteration.Prescribe.Whole

theorem level_recipes {E : EventualMaps (Whole L X Y) R} (cl : NoLists P) (cc : ρ.QuotientCC (height 1))
    (A : Wide P) (cp : CountPool P)
    (fix : FixedHead ρ E) (x : Domain → Real R) (p : P) :
    ∃ q ≤ p, ∃ γ : Mu, ∃ (I : Type) (idx : I → Domain) (a : I → P)
      (n : I → Recipe (Raw V X Y)) (r : Set (Sites V X Y)),
      Rich (sites ∘ n) idx a r q ∧ ∀ i, a i ≤ p ∧ (n i).Countable ∧
        EqualReal ρ (a i) (x (idx i)) (Map.real (E.read γ) (readsRaw L (n i))) := by
  let S := {t : Domain × P × Mu // t.2.1 ≤ p ∧ ∀ δ ≥ t.2.2, ∃ y,
    EqualReal ρ t.2.1 (x t.1) (Map.real (E.read δ) y)}
  let pos := fun t : S => t.val.1
  let atP := fun t : S => t.val.2.1
  have many : Rich (fun _ : S => (∅ : Set Unit)) pos atP ∅ p := by
    intro q l b _ _
    obtain ⟨s,k,γ,h⟩ := reading cp cl cc E (x b) q
    exact ⟨s,k,⟨(b,s,γ),k.trans l,h⟩,le_rfl,le_rfl,Subset.rfl,inter_subset_left⟩
  obtain ⟨q,l,J,g,γ,z,h⟩ := many.chooseKey A (fun t => t.val.2.2) mu_le
  let D (j : J) (s : P) (u : Recipe (Raw V X Y)) := u.Countable ∧
    EqualReal ρ s (x (pos (g j))) (Map.real (E.read γ) (readsRaw L u))
  have dense (j : J) (s) (k : s ≤ atP (g j)) : ∃ t ≤ s, ∃ u, D j t u := by
    obtain ⟨y,w⟩ := (g j).property.2 γ (h j).1.le
    obtain ⟨t,d,u,sm,f,b⟩ := nice cp cl (trace_cc cp L) y s
    refine ⟨t,d,Recipe.move Whole.flat u,sm.image _,?_⟩
    intro m n o v
    have e := (b.equal m n).lift (fix γ)
    have a := (flatten f m n).lift (fix γ)
    exact (w m n o (v.trans (d.trans k))).trans ((e _ v).trans (a _ v))
  obtain ⟨K,c,b,v,w,hv⟩ := z.extend D dense
  let ν := pos ∘ g ∘ c
  have ab : Abundant ν (fun i o => o ≤ b i) q := by
    intro o e a
    obtain ⟨t,d,i,m,y,_⟩ := w o e a ∅ (by simp)
    exact ⟨t,d,i,m,y⟩
  have sm (i) : #(sites (v i)) < height 1 :=
    (mk_le_aleph0_iff.mpr (sites_count (hv i).2.1).to_subtype).trans_lt (height_reg 0).unct
  obtain ⟨t,d,r,_,room⟩ := A.root_search ab (s := sites ∘ v) sm (fun _ _ _ e l => e.trans l)
  exact ⟨t,d.trans l,γ,K,ν,b,v,r,room,fun i =>
    ⟨(hv i).1.trans (g (c i)).property.1,(hv i).2⟩⟩

theorem missing_tag {j : Index (height 1)} {b : Bool}
    (miss : (lit (C.key j) b)ᶜ.atCond p) {v : Vertices} {i : Mu} {q : P}
    (l : q ≤ p) (h : (marked C v i).atCond q) : tag j b ≠ i := by
  obtain ⟨d,rfl,m⟩ := marked_at.mp h
  intro e
  obtain ⟨rfl,rfl⟩ := tag_unique e
  exact miss _ l m

def FreePositions {D : Type} (list : I → D → Vertices) (tag : D → Mu)
    (f : Fin 3 → I) (z : Vertices → Mu → Mu) :=
  ∀ l, Free (Tags.G (tag l)) z (list (f 0) l) (list (f 1) l) (list (f 2) l)

theorem named_delta (cl : NoLists P) (cc : ρ.QuotientCC (height 1))
    (A : Wide P) (cp : CountPool P)
    {E : EventualMaps (Whole (codes π C) X Y) R} (fix : FixedHead ρ E)
    (x : Domain → Real R) {j : Index (height 1)} {b : Bool} (miss : (lit (C.key j) b)ᶜ.atCond p) :
    ∃ q ≤ p, ∃ (I : Type) (idx : I → Domain) (a : I → P)
      (s : I → Set (Sites Vertices X Y)) (root : Set (Sites Vertices X Y))
      (D : Type) (_ : Countable D) (list : I → D → Vertices) (tag : D → Mu) (β : Mu),
      Rich s idx a root q ∧ (∀ i, #(s i) < ℵ₁) ∧
      (∀ i, Injective (list i)) ∧ (∀ i k, s i ∩ s k ⊆ root → ∀ l m, list i l ≠ list k m) ∧
      (∀ l, Arrays.tag j b ≠ tag l) ∧ Labels.zero < β ∧
      ∀ (f : Fin 3 → I), Apart s root f → ∀ t : P, (∀ i, t ≤ a (f i)) →
        (∀ z, (π.proj t).Matches (uncurry z) → FreePositions list tag f z) →
        ∀ w, ρ.proj w ≤ t →
          (edgesAt x β (idx (f 0)) (idx (f 1)) (idx (f 2))).atCond w := by
  obtain ⟨q,l,γ,I,m,y,n,r,z,h⟩ := level_recipes cl cc A cp fix x p
  obtain ⟨v,k,J,g,d,u,w,c,eq⟩ := z.layouts A (fun i => (h i).2.1)
  obtain ⟨o,m',K,e,a,U,many,ok⟩ := w.prefixes A cl π C d.q
  obtain ⟨lab,freeze⟩ := freeze d.q U π C
  obtain ⟨β,pos,bound⟩ := d.bound u lab (codes π C) ρ
  let t := g ∘ e
  let list := fun i => d.q.list (e i)
  let tag := fun l => U.tag (.inr l)
  refine ⟨o,m'.trans (k.trans l),K,m ∘ t,a,sites ∘ n ∘ t,r,d.q.L,d.q.list_small,list,tag,
    β,many,?_,?_,?_,?_,pos,?_⟩
  · exact fun i => lt_aleph_one_iff.mpr (mk_le_aleph0_iff.mpr
      (sites_count (h (t i)).2.1).to_subtype)
  · intro i l m a
    exact Sum.inr.inj ((d.q.single _).injective a)
  · intro i k sub l m same
    have mem (i l) : Sum.inl (list i l) ∈ sites (n (t i)) := by
      have j : list i l ∈ vertices (n (t i)) := by
        change list i l ∈ (vertices ∘ n ∘ g) (e i)
        rw [← c.1.1]
        exact ⟨.inr l,rfl⟩
      exact Or.inl ⟨_,j,rfl⟩
    exact c.1.2 (e i) l (sub ⟨mem i l,by
      change Sum.inl (list i l) ∈ sites (n (t k))
      rw [same]
      exact mem k m⟩)
  · obtain ⟨i,_⟩ := many.one
    exact fun l => missing_tag miss ((ok i).1.trans (h (t i)).1) ((ok i).2.1 (.inr l))
  · intro f apart t' below free
    have sep : d.Separate (e ∘ f) := c.separate apart
    have fr := freeze (e ∘ f) sep.q t' (fun i => (ok _).2.down (below i)) free
    refine bound (e ∘ f) sep t' fr (E.read γ) (fix γ) (fun i => x (m (t (f i)))) ?_
    intro i y z
    rw [eq]
    exact ((h _).2.2 y z).down ((below i).trans (ok _).1)

end Continuum.Preparation.Batch.Arrays
end
