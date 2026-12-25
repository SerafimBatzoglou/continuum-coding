import Continuum.LocalActivity

/-! # Local countable recipes with projected cones decided simultaneously -/

noncomputable section
namespace Continuum.Preparation.Batch.Arrays
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Prescribe SmallName Test
open BooleanTest.Game (left_at right_at pick_at)
variable {P R V I J X Y : Type} [Preorder P] [Preorder R] {p q : P}
    {ρ : Projection R P} {m : ℕ} {L : LabelsAt P V}

open Exclusion

theorem covers (b : CountPool P) (cl : NoLists P) (cc : ρ.QuotientCC (height 1))
    (T : ℕ → Set R) (anti : ∀ n, (T n).Pairwise Incompatible) (p : P) :
    ∃ q ≤ p, ∃ t : ℕ → Set R, (∀ i, t i ⊆ T i) ∧ (∀ i, (t i).Countable) ∧
      (∀ i, ∀ x ∈ t i, (cone (ρ.proj x)).atCond q) ∧
      ∀ i, ∀ x ∈ T i, Compatible q (ρ.proj x) → x ∈ t i := by
  let D (i : ℕ) (s : Set R) (r : P) :=
    s.Countable ∧ ∀ x ∈ T i, Compatible r (ρ.proj x) → x ∈ s
  obtain ⟨r,l,f⟩ := cl (mk_nat.trans_lt (height_reg 0).unct)
    (fun i s => Value.close (D i s)) p (by
      intro i
      apply (some_at ..).mpr
      intro z _
      obtain ⟨q,k,s,sm,m⟩ := active b cc (anti i) z
      exact ⟨q,k,s,fun _ w => ⟨_,le_rfl,sm,fun x h ⟨v,d,e⟩ => m x h ⟨v,d.trans w,e⟩⟩⟩)
  choose s hit using f
  have sm (i) : (s i).Countable := by
    obtain ⟨_,_,h,_⟩ := hit i r le_rfl
    exact h
  let S := ⋃ i, s i
  have small : S.Countable := countable_iUnion sm
  obtain ⟨q,k,h⟩ := decide cl
    ((mk_le_aleph0_iff.mpr small.to_subtype).trans_lt (height_reg 0).unct)
    (fun x : S => ρ.proj x.val) r
  let t (i) := {x ∈ T i | x ∈ s i ∧ Compatible q (ρ.proj x)}
  refine ⟨q,k.trans l,t,fun _ _ m => m.1,fun i => (sm i).mono (fun _ m => m.2.1),
    fun i x m => h ⟨x,mem_iUnion.mpr ⟨i,m.2.1⟩⟩ m.2.2,?_⟩
  rintro i x m ⟨v,d,e⟩
  obtain ⟨w,o,_,g⟩ := hit i v (d.trans k)
  exact ⟨m,g _ m ⟨w,le_rfl,o.trans e⟩,v,d,e⟩

theorem nice (b : CountPool P) (cl : NoLists P) (cc : ρ.QuotientCC (height 1))
    (x : Real R) (p : P) :
    ∃ q ≤ p, ∃ u : Recipe R, u.Countable ∧ (∀ n r, (n,r) ∈ u → (cone (ρ.proj r)).atCond q) ∧
      LocalReal ρ q x u := by
  let y (n : ℕ) := x (Cantor.unpair n).1 (Cantor.unpair n).2
  choose T sub anti pred using fun n => antichain {r | (y n).atCond r}
  obtain ⟨q,l,t,d,sm,below,all⟩ := covers b cl cc T anti p
  have e (n) : BelowFirst ρ q (y n) (⨆ r : t n, cone r.val) := by
    intro r k
    constructor
    · intro h
      apply (some_at ..).mpr
      intro s m
      obtain ⟨v,hv,w,e,f⟩ := pred n s (Value.down _ m h)
      have g : v ∈ t n := all n _ hv ⟨ρ.proj w, (ρ.mono (e.trans m)).trans k, ρ.mono f⟩
      exact ⟨w,e,⟨v,g⟩,fun _ a => ⟨_,le_rfl,a.trans f⟩⟩
    · have le : (⨆ r : t n, cone r.val) ≤ y n :=
        iSup_le fun a => le_cone.mpr (sub n (d n a.property))
      exact le r
  let u : Recipe R := {a | a.2 ∈ t a.1}
  have count : u.Countable := by
    have g : (⋃ n, Prod.mk n '' t n).Countable := countable_iUnion fun n => (sm n).image _
    apply g.mono
    intro a ha
    apply mem_iUnion.mpr
    exact ⟨a.1,a.2,ha,rfl⟩
  refine ⟨q,l,u,count,below,?_⟩
  intro n r k
  change (y n).atCond r ↔ _
  rw [e n r k,some_at]
  constructor
  · intro m s a
    obtain ⟨b,d,v,z⟩ := m s a
    obtain ⟨w,f,g⟩ := z b le_rfl
    exact ⟨w,f.trans d,v,v.property,g⟩
  · intro m s a
    obtain ⟨b,d,v,z,g⟩ := m s a
    exact ⟨b,d,⟨v,z⟩,fun _ e => ⟨_,le_rfl,e.trans g⟩⟩


theorem reading {T : Type} [Preorder T] {π : Projection R P} (b : CountPool P) (cl : NoLists P)
    (rel : π.QuotientCC (height 1)) (e : EventualMaps T R) (x : Real R) (p : P) :
    ∃ q ≤ p, ∃ γ : Mu, ∀ δ ≥ γ, ∃ y : Real T, EqualReal π q x (Map.real (e.read δ) y) := by
  obtain ⟨q,l,u,sm,_,h⟩ := nice b cl rel x p
  let _ := sm.to_subtype
  choose b good using fun a : u => e.eventual a.val.2
  obtain ⟨γ,bound⟩ := bound_mu (countable_range b)
  refine ⟨q,l,γ,fun δ d => ?_⟩
  choose v hit using fun a : u => good a δ ((bound _ (mem_range_self a)).le.trans d)
  let y : Real T := fun m k => ⨆ r : {r | (Cantor.pair m k,r) ∈ u},
    v ⟨(_,r.val),r.property⟩
  refine ⟨y,?_⟩
  have eq : Map.real (e.read δ) y = interpreted u := by
    funext m k
    simp only [Map.real,y,map_iSup,hit,interpreted]
  rw [eq]
  exact h.equal

theorem flatten {u : Recipe (Whole L X Y)}
    (fixed : ∀ n r, (n,r) ∈ u → (cone r.1.1.first).atCond p) :
    EqualReal (Whole.head L X Y) p (interpreted u) (readsRaw L (Recipe.move Whole.flat u)) := by
  intro m k r l
  rw [interpreted,some_at]
  constructor
  · intro h s d
    obtain ⟨b,e,v,g⟩ := h s d
    obtain ⟨t,a,f⟩ := g b le_rfl
    exact ⟨t,a.trans e,Whole.flat v.val,⟨(_,v.val),v.property,rfl⟩,
      ⟨⟨⟨le_rfl,f.1.1.2⟩,f.1.2⟩,f.2⟩⟩
  · intro h s d
    obtain ⟨b,e,_,⟨⟨n,v⟩,g,eq⟩,f⟩ := h s d
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨z,a,j⟩ := fixed _ _ g _ ((e.trans d).1.1.1.trans l)
    let U := Whole.head L X Y
    obtain ⟨w,u,v'⟩ := U.lift b z a
    have h : w ≤ Whole.atBase L v.1.1.first (Whole.flat v) :=
      ⟨⟨⟨v'.trans j,(u.trans f).1.1.2⟩,(u.trans f).1.2⟩,(u.trans f).2⟩
    exact ⟨w,u.trans e,⟨v,g⟩,fun _ a => ⟨_,le_rfl,a.trans h⟩⟩
end Continuum.Preparation.Batch.Arrays
end
