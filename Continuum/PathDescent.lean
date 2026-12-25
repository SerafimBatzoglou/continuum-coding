import Continuum.ProjectedPairs

/-! # A smaller chain condition cannot create the first projected branch -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


variable {R : Type} [Preorder R] {τ : Cardinal.{0}} {G : Ranked R P ρ}
    {a c d : R} {u : Set I}

variable {π : Projection R P} {μ β : Cardinal.{0}} {B : Levels P β μ}
  {X : Path R μ} {u v : Index β} {o t h₀ : Index μ}

variable {S : Set (Index β)} {z : Index μ × Index μ}

theorem Separates.conflict {z' : Index μ × Index μ}
    (m : Separates B h₀ z u v p) (n : Separates B h₀ z' u v q)
    (co : Compatible p q) (t : z.2 < z'.1) : False := by
  obtain ⟨r,d,e⟩ := co
  exact m.2.2 r d ((n.1 _ t r e).mp (Value.down _ d m.2.1))

theorem CofinalPath.intervals (m : CofinalPath (moveTree π B) a X)
    (s : Pools P θ τ ρ) (reg : RegularHeight μ) (lt : ρ < μ)
    (cp : ClosurePoints μ P) (no : ∀ p ≤ π.proj a, ∀ y, ¬ CofinalPath B p y) :
    ∃ F : Index ρ → DecisionRow (π.proj a) (Opposite B π X a),
      (∀ j k, j < k → InOrder (fun u v => u.2 < v.1) (F j) (F k)) ∧
      ∃ q ≤ π.proj a, ∃ h, ∀ j b, Compatible b.val q → ((F j).val b).2 < h := by
  have ex : Extensible ρ (π.proj a) (Opposite B π X a) (fun u v => u.2 < v.1) := by
    intro q l U small
    obtain ⟨j,t⟩ := reg.strict_bound (small.trans lt) (fun z : U => z.val.2)
    obtain ⟨r,d,k,h⟩ := m.opposite no l j
    exact ⟨r,d,(j,k),h,fun z v => t ⟨z,v⟩⟩
  obtain ⟨F,g⟩ := s.successive ex
  let D (j : Index ρ) (_ k : Index μ) (x : P) := ∃ b, x ≤ b.val ∧ ((F j).val b).2 = k
  obtain ⟨o⟩ := Index.nonempty reg.unct.le
  obtain ⟨q,l,h,u,k⟩ := cp _ ((mk_ord_toType _).trans_lt lt) D (by
    rintro j _ _ _ _ _ ⟨b,v,rfl⟩ ⟨c,w,rfl⟩ ⟨z,d,e⟩
    have eq : b = c := Subtype.ext (by
      by_contra ne
      exact (F j).row.anti b.property c.property ne ⟨z,d.trans v,e.trans w⟩)
    rw [eq]) (π.proj a) o
  refine ⟨F,g,q,l,h,?_⟩
  rintro j b ⟨z,d,e⟩
  exact k j _ u _ z e ⟨b,d,rfl⟩

theorem CofinalPath.descend (m : CofinalPath (moveTree π B) a X)
    (s : Pools P θ τ ρ) (cc : π.QuotientCC ρ) (reg : RegularHeight μ) (lt : ρ < μ)
    (cp : ClosurePoints μ P) (low : ClosurePoints ρ P) :
    ∃ p ≤ π.proj a, ∃ y, CofinalPath B p y := by
  by_contra! no
  obtain ⟨F,hist,p,l,h,tall⟩ := m.intervals s reg lt cp no
  obtain ⟨q,k,S,sz,bd⟩ := label_bound s cc B X h p
  let D (w : S × S) (_ j : Index ρ) (x : P) := ∃ b, x ≤ b.val ∧
    Separates B h ((F j).val b) w.1.val w.2.val x
  obtain ⟨o⟩ := Index.nonempty s.high.unct.le
  obtain ⟨r,d,t,e,g⟩ := low _ ((Iteration.ListName.prod s.inf sz sz).trans_lt s.gap) D (by
    rintro w _ i j x y ⟨b,u,v⟩ ⟨c,z,n⟩ co
    obtain ⟨a',f,y'⟩ := co
    rcases lt_trichotomy i j with lt|eq|lt
    · exact False.elim (v.conflict n ⟨a',f,y'⟩ (hist i j lt b c ⟨_,f.trans u,y'.trans z⟩))
    · exact eq
    exact False.elim (n.conflict v ⟨a',y',f⟩ (hist j i lt c b ⟨_,y'.trans z,f.trans u⟩))) q o
  obtain ⟨y,n,z,c,w⟩ := (F t).row.pred r (d.trans (k.trans l))
  let b : (F t).row.dom := ⟨y,n⟩
  have zp := c.trans (d.trans k)
  have lt := tall t b ⟨z,w,zp⟩
  have active : Opposite B π X a ((F t).val b) z := by
    obtain ⟨u,x,r,y,h,t,v,e,g⟩ := (F t).ok b
    exact ⟨u,x,r,y,h,t,w.trans v,w.trans e,g⟩
  obtain ⟨x,f,u,v,o'⟩ := active.separates m bd (c.trans d) lt
  exact (lt_irrefl t) (g (u,v) _ e t x (f.trans c) ⟨b,f.trans w,o'⟩)

end Continuum.Preparation.Batch.Grove
end
