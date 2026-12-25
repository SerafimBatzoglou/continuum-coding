import Continuum.ProductCriterion

/-! # §8. Preventing a first branch without a bound on level sizes

The types X i are the levels. Unique predecessors give maps to earlier
levels which commute on triples. Only possible decisions are counted.
-/

namespace Continuum.GroundBranch
open Cardinal
variable {ρ τ : Cardinal.{0}} {P : Type} [Preorder P] {p₀ : P}
    {X : Index ρ → Type}

/-- The projection maps of a tree of height ρ. -/
structure System (X : Index ρ → Type) where
  down : ∀ {i j}, i < j → X j → X i
  commute : ∀ {i j k} (a : i < j) (b : j < k) (x : X k),
    down a (down b x) = down (a.trans b) x

variable {T : System X}

def Branch (T : System X) := ∃ f : ∀ i, X i, ∀ i j (l : i < j), T.down l (f j) = f i

structure Decisions (T : System X) (p₀ : P) where
  atNode : ∀ i, X i → P → Prop
  dense : ∀ i p, p ≤ p₀ → ∃ q ≤ p, ∃ x, atNode i x q
  unique : ∀ {i x y p q}, atNode i x p → atNode i y q → Compatible p q → x = y
  coherent : ∀ {i j x y p q} (l : i < j),
    atNode i x p → atNode j y q → Compatible p q → T.down l y = x

namespace Decisions
variable (d : Decisions T p₀)

def possible (i : Index ρ) := {x : X i // ∃ p, d.atNode i x p}

theorem small (cc : ChainCondition τ P) (i : Index ρ) : #(d.possible i) < τ := by
  by_contra! big
  choose q a using fun x : d.possible i => x.property
  obtain ⟨x,y,ne,c⟩ := cc.many q big
  exact ne (Subtype.ext (d.unique (a x) (a y) c))

theorem separate (no : ¬ Branch T) (i : Index ρ) :
    ∃ j, ∃ a : i < j, ∀ k (b : j < k), ∃ x y : d.possible k,
      T.down (a.trans b) x.val = T.down (a.trans b) y.val ∧
      T.down b x.val ≠ T.down b y.val := by
  obtain ⟨p,l,u,h⟩ := d.dense i p₀ le_rfl
  have split : ∃ j, i < j ∧ ∃ q ≤ p, ∃ r ≤ p, ∃ x y : X j,
      d.atNode j x q ∧ d.atNode j y r ∧ x ≠ y := by
    by_contra! bad
    have single (j q r) (a : q ≤ p) (b : r ≤ p) (x y : X j)
        (s : d.atNode j x q) (t : d.atNode j y r) : x = y := by
      rcases lt_trichotomy i j with lt|rfl|lt
      · exact bad j lt q a r b x y s t
      · exact (d.unique s h ⟨q,le_rfl,a⟩).trans (d.unique t h ⟨r,le_rfl,b⟩).symm
      · exact (d.coherent lt s h ⟨q,le_rfl,a⟩).symm.trans (d.coherent lt t h ⟨r,le_rfl,b⟩)
    choose q e f m using fun j => d.dense j p l
    apply no
    refine ⟨f,fun j k lt => ?_⟩
    obtain ⟨r,v,y,w⟩ := d.dense k (q j) ((e j).trans l)
    rw [single k _ _ (e k) (v.trans (e j)) _ _ (m k) w]
    exact d.coherent lt (m j) w ⟨r,v,le_rfl⟩
  obtain ⟨j,a,q,v,r,w,x,y,s,t,ne⟩ := split
  refine ⟨j,a,fun k b => ?_⟩
  obtain ⟨q',v',x',s'⟩ := d.dense k q (v.trans l)
  obtain ⟨r',w',y',t'⟩ := d.dense k r (w.trans l)
  refine ⟨⟨x',q',s'⟩,⟨y',r',t'⟩,?_,?_⟩
  · exact (d.coherent _ h s' ⟨q',v'.trans v,le_rfl⟩).trans
      (d.coherent _ h t' ⟨r',w'.trans w,le_rfl⟩).symm
  · exact fun e => ne ((d.coherent b s s' ⟨q',v',le_rfl⟩).symm.trans
      (e.trans (d.coherent b t t' ⟨r',w',le_rfl⟩)))

include d in
theorem ground (cc : ChainCondition τ P) (inf : ℵ₀ ≤ τ)
    (reg : RegularHeight ρ) (lt : τ < ρ) : Branch T := by
  by_contra no
  choose j a diff using d.separate no
  obtain ⟨i,k,sep,below⟩ := reg.intervals lt j
  choose x y same apart using fun t => diff (i t) k (below t)
  let g := fun t => (x t,y t)
  have strict (s t) (l : s < t) (e : g s = g t) : False := by
    have ex : x s = x t := congrArg Prod.fst e
    have ey : y s = y t := congrArg Prod.snd e
    have z := congrArg (T.down (sep s t l)) (same t)
    rw [T.commute,T.commute] at z
    apply apart s
    rw [ex,ey]
    exact z
  have inj : Function.Injective g := by
    intro s t e
    exact le_antisymm (not_lt.mp (fun l => strict t s l e.symm))
      (not_lt.mp (fun l => strict s t l e))
  have big : τ ≤ #(d.possible k × d.possible k) :=
    (mk_ord_toType _).symm.le.trans (mk_le_of_injective inj)
  simp only [mk_prod,lift_id] at big
  exact (mul_lt_of_lt inf (d.small cc k) (d.small cc k)).not_ge big

end Decisions

open Value

/-- Any Boolean name which picks one node per level and respects the
predecessor maps already gives a branch in the ground. -/
theorem no_first (T : System X) (cc : ChainCondition τ P) (inf : ℵ₀ ≤ τ)
    (reg : RegularHeight ρ) (lt : τ < ρ) (p : P)
    (f : ∀ i, X i → Value P)
    (total : ∀ i, (⨆ x, f i x).atCond p)
    (single : ∀ i x y q, q ≤ p → (f i x).atCond q → (f i y).atCond q → x = y)
    (pred : ∀ i j (a : i < j) y q, q ≤ p → (f j y).atCond q →
      (f i (T.down a y)).atCond q) : Branch T := by
  apply Decisions.ground (p₀ := p) _ cc inf reg lt
  refine ⟨fun i x q => q ≤ p ∧ (f i x).atCond q,?_,?_,?_⟩
  · intro i r l
    obtain ⟨q,d,x,h⟩ := (some_at ..).mp (total i) r l
    exact ⟨q,d,x,d.trans l,h⟩
  · rintro i x y q r a b ⟨t,u,v⟩
    exact single i x y t (u.trans a.1) (Value.down _ u a.2) (Value.down _ v b.2)
  · rintro i j x y q r l a b ⟨t,u,v⟩
    exact single i _ x t (u.trans a.1)
      (Value.down _ v (pred i j l y r b.1 b.2)) (Value.down _ u a.2)

end Continuum.GroundBranch
