import Continuum.EventualMaps

/-! # Real names have countable descriptions locally over the closed forcing -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

open BooleanTest Test
variable {B : Set Mu} {z w : V → Mu → Mu}

open Preparation Exclusion
variable {X Y : Type} [Preorder R] {π : Projection R P}

variable {T : Type} [Preorder T]

def LocalReal (π : Projection R P) (p : P) (x : Real R) (u : Recipe R) :=
  ∀ n r, π.proj r ≤ p → ((pack x).bit n r ↔ (Recipe.read u).bit n r)

theorem local_nice (cl : ShortClosed ℵ₁ P)
    (rel : π.QuotientCC ℵ₁) (x : Real R) (p : P) :
    ∃ q ≤ p, ∃ u : Recipe R, u.Countable ∧ (∀ n r, (n,r) ∈ u → q ≤ π.proj r) ∧
      LocalReal π q x u := by
  let y (n : ℕ) := x (Cantor.unpair n).1 (Cantor.unpair n).2
  let d (n : ℕ) (q : P) := ∃ t : Set R, t.Countable ∧ (∀ r ∈ t, q ≤ π.proj r) ∧
    BelowFirst π q (y n) (⨆ r : t, cone r.val)
  obtain ⟨q,l,h⟩ := Batch.together regular_mu cl (mk_nat.trans_lt aleph0_lt_aleph_one) p d
    (fun i z _ => local_cover cl rel (y i) z) (by
      rintro n a b k ⟨t,sm,le,e⟩
      exact ⟨t,sm,fun r hr => k.trans (le r hr),e.down k⟩)
  choose t sm le e using h
  let u : Recipe R := {a | a.2 ∈ t a.1}
  have count : u.Countable := by
    have g : (⋃ n, Prod.mk n '' t n).Countable := countable_iUnion fun n => (sm n).image _
    apply g.mono
    intro a ha
    apply mem_iUnion.mpr
    exact ⟨a.1,a.2,ha,rfl⟩
  refine ⟨q,l,u,count,le,?_⟩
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

def interpreted (u : Recipe R) : Real R :=
  fun m k => ⨆ a : {r | (Cantor.pair m k,r) ∈ u}, cone a.val

theorem interpreted_at (u : Recipe R) (n : ℕ) (r : R) :
    (pack (interpreted u)).bit n r ↔ (Recipe.read u).bit n r := by
  let f (j : ℕ) := ⨆ a : {s | (j,s) ∈ u}, cone a.val
  change (f (Cantor.pair (Cantor.unpair n).1 (Cantor.unpair n).2)).atCond r ↔ _
  rw [Cantor.pair_unpair]
  simp only [f,some_at]
  constructor
  · intro h s l
    obtain ⟨a,k,b,g⟩ := h s l
    obtain ⟨c,d,v⟩ := g a le_rfl
    exact ⟨c,d.trans k,b,b.property,v⟩
  · intro h s l
    obtain ⟨a,k,b,g,v⟩ := h s l
    exact ⟨a,k,⟨b,g⟩,fun _ d => ⟨_,le_rfl,d.trans v⟩⟩



def EqualReal (π : Projection R P) (p : P) (x y : Real R) :=
  ∀ m k, BelowFirst π p (x m k) (y m k)

theorem LocalReal.equal {x : Real R} {u : Recipe R} (h : LocalReal π p x u) :
    EqualReal π p x (interpreted u) := by
  intro m k r l
  have g := (h (Cantor.pair m k) r l).trans (interpreted_at u _ r).symm
  simpa only [pack,bits,Cantor.unpair_pair] using g

theorem relative_reading (cl : ShortClosed ℵ₁ P)
    (rel : π.QuotientCC ℵ₁) (e : EventualMaps T R) (x : Real R) (p : P) :
    ∃ q ≤ p, ∃ γ : Mu, ∀ δ ≥ γ, ∃ y : Real T, EqualReal π q x (Map.real (e.read δ) y) := by
  obtain ⟨q,l,u,sm,_,h⟩ := local_nice cl rel x p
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

theorem BelowFirst.lift {ρ : Projection T P} {F : Map R T}
    (fix : ∀ a, F (pull π (cone a)) = pull ρ (cone a))
    {x y : Value R} (h : BelowFirst π p x y) : BelowFirst ρ p (F x) (F y) := by
  have eq := congrArg F h.eq
  rw [map_inf,map_inf,fix] at eq
  intro r l
  have m : (pull ρ (cone p)).atCond r := fun _ k => ⟨_,le_rfl,k.trans l⟩
  have j := congrArg (fun v : Value T => v.atCond r) eq
  simpa only [inf_at,m,true_and] using Iff.of_eq j

end Continuum.Iteration.Prescribe
end
