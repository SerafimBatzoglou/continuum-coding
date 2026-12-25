module

public import Continuum.OrdinalBound
public import Continuum.Recipes

/-!
# Reading countable decisions from one sufficiently high level

Keep both sides of every deciding antichain. This allows reconstruction
by countable unions and finite intersections, avoiding arbitrary complements
of open decisions. The resulting Cohen names are countable.
-/

@[expose] public section
namespace Continuum.LevelReading
open Set

variable {I H : Type}

def Matches (p : Cohen I ℕ) (f : I → ℕ) : Prop :=
  ∀ i ∈ p.supp, p.val i = some (f i)

theorem Matches.weaken {p q : Cohen I ℕ} {f : I → ℕ} (h : Matches p f) (le : p ≤ q) :
    Matches q f := by
  intro i hi
  have hs : i ∈ p.supp := by
    change p.val i ≠ none
    rw [le i hi]
    exact hi
  exact (le i hi).symm.trans (h i hs)

open Classical in
noncomputable def join (p q : Cohen I ℕ) : Cohen I ℕ where
  val i := if i ∈ p.supp then p.val i else q.val i
  fin := (p.fin.union q.fin).subset fun i hi => by
    by_cases h : i ∈ p.supp
    · exact Or.inl h
    · exact Or.inr (by simpa [h] using hi)

theorem matches_pair (p q : Cohen I ℕ) (f : I → ℕ) :
    Matches p f ∧ Matches q f ↔ join p q ≤ q ∧ Matches (join p q) f := by
  constructor
  · rintro ⟨hp, hq⟩
    constructor
    · intro i hi
      by_cases h : i ∈ p.supp
      · simp [join, h, hp i h, hq i hi]
      · simp [join,h]
    · intro i hi
      by_cases h : i ∈ p.supp
      · simpa [join, h] using hp i h
      · have mem : i ∈ q.supp := by
          change (join p q).val i ≠ none at hi
          change q.val i ≠ none
          simpa [join, h] using hi
        simpa [join, h] using hq i mem
  · rintro ⟨le,h⟩
    exact ⟨h.weaken (fun i hi => by simp [join, hi]), h.weaken le⟩

/-- Every sufficiently high level admits a countable positive Cohen
name for the event, uniform over all histories under consideration. -/
def Readable (level : Mu → H → I → ℕ) (event : Set H) : Prop :=
  ∃ δ : Mu, ∀ γ ≥ δ, ∃ u : Set (Cohen I ℕ), u.Countable ∧
    ∀ h, h ∈ event ↔ ∃ p ∈ u, Matches p (level γ h)

namespace Readable
variable {level : Mu → H → I → ℕ}

theorem all : Readable level univ := by
  refine ⟨Labels.zero, fun _ _ => ⟨{⊤}, countable_singleton _, ?_⟩⟩
  intro h
  exact iff_of_true (mem_univ _) ⟨⊤, mem_singleton _, fun _ hi => (hi rfl).elim⟩

theorem inter {s t : Set H} (a : Readable level s) (b : Readable level t) :
    Readable level (s ∩ t) := by
  obtain ⟨δ, a⟩ := a
  obtain ⟨ε, b⟩ := b
  refine ⟨max δ ε, ?_⟩
  intro γ ge
  obtain ⟨u, su, hu⟩ := a γ (le_of_max_le_left ge)
  obtain ⟨v, sv, hv⟩ := b γ (le_of_max_le_right ge)
  let d : Set (Cohen I ℕ × Cohen I ℕ) := {x | x ∈ u ×ˢ v ∧ join x.1 x.2 ≤ x.2}
  have small : d.Countable := (su.prod sv).mono fun _ hx => hx.1
  refine ⟨(fun x => join x.1 x.2) '' d, small.image _, ?_⟩
  intro h
  rw [mem_inter_iff, hu h, hv h]
  constructor
  · rintro ⟨⟨p,hp,hit⟩,⟨q,hq,hit'⟩⟩
    obtain ⟨le, good⟩ := (matches_pair _ _ _).mp ⟨hit, hit'⟩
    exact ⟨_, ⟨(p,q), ⟨⟨hp,hq⟩,le⟩,rfl⟩,good⟩
  · rintro ⟨_,⟨⟨p,q⟩,⟨⟨hp,hq⟩,le⟩,rfl⟩,good⟩
    obtain ⟨hit,hit'⟩ := (matches_pair p q _).mpr ⟨le,good⟩
    exact ⟨⟨p,hp,hit⟩,⟨q,hq,hit'⟩⟩

theorem some_of_countable {D : Type} [Countable D] (s : D → Set H)
    (good : ∀ d, Readable level (s d)) : Readable level {h | ∃ d, h ∈ s d} := by
  unfold Readable at good
  choose δ read using good
  obtain ⟨ε, high⟩ := bound_mu (countable_range δ)
  refine ⟨ε, ?_⟩
  intro γ ge
  choose u su hu using fun d => read d γ ((high _ (mem_range_self d)).le.trans ge)
  refine ⟨⋃ d, u d, countable_iUnion su, ?_⟩
  intro h
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨p,hp,hit⟩ := (hu d h).mp hd
    exact ⟨p,mem_iUnion.mpr ⟨d,hp⟩,hit⟩
  · rintro ⟨p,hp,hit⟩
    obtain ⟨d,hd⟩ := mem_iUnion.mp hp
    exact ⟨d,(hu d h).mpr ⟨p,hd,hit⟩⟩

theorem every_finite {D : Type} (s : D → Set H) {d : Set D} (fin : d.Finite)
    (good : ∀ x ∈ d, Readable level (s x)) :
    Readable level {h | ∀ x ∈ d, h ∈ s x} := by
  induction d, fin using Set.Finite.induction_on with
  | empty => simpa using (all (level := level))
  | @insert x d _ _ ih =>
    have eq : {h | ∀ y ∈ insert x d, h ∈ s y} = s x ∩ {h | ∀ y ∈ d, h ∈ s y} := by
      ext h
      simp
    rw [eq]
    exact (good _ (mem_insert _ _)).inter (ih fun _ hy => good _ (mem_insert_of_mem _ hy))

end Readable

/-- A test of one actual node at an infinite level in the selected tree. -/
structure Query (I : Type) where
  index : I
  side : Bool
  height : Mu
  number : ℕ

/-- Positive conditions from a deciding antichain. -/
structure Decision (I : Type) where
  terms : Set (Finset (Query I))
  small : terms.Countable

/-- The universe of histories H can be arbitrary. Numbering the nodes
on each infinite level identifies predecessor maps with maps on naturals.
Below the first numbered level the values need not be used. -/
structure Branches (I H : Type) where
  start : Mu
  level : Mu → H → I → ℕ
  side : H → I → Bool
  pred : I → Bool → Mu → Mu → ℕ → ℕ
  coherent : ∀ h i ν γ, start ≤ ν → ν ≤ γ →
    pred i (side h i) ν γ (level γ h i) = level ν h i

namespace Branches
variable (b : Branches I H)

def accepts (x : Query I) : Set H :=
  {h | b.side h x.index = x.side ∧ b.level x.height h x.index = x.number}

def event (d : Decision I) : Set H :=
  {h | ∃ t : d.terms, ∀ x ∈ t.val, h ∈ b.accepts x}

def Above (d : Decision I) : Prop :=
  ∀ t ∈ d.terms, ∀ x ∈ t, b.start ≤ x.height

theorem test (x : Query I) (ht : b.start ≤ x.height)
    (hs : Readable b.level {h | b.side h x.index = x.side}) :
    Readable b.level (b.accepts x) := by
  classical
  obtain ⟨δ, hs⟩ := hs
  refine ⟨max δ x.height, ?_⟩
  intro γ le
  have ge := le_of_max_le_right le
  obtain ⟨u, small, read⟩ := hs γ (le_of_max_le_left le)
  let one (n : ℕ) : Cohen I ℕ := {
    val i := if i = x.index then some n else none
    fin := (finite_singleton x.index).subset (fun i hi => by
      by_contra no
      have ne : i ≠ x.index := no
      simp [ne] at hi) }
  have hit (n) (h : H) : Matches (one n) (b.level γ h) ↔ n = b.level γ h x.index := by
    constructor
    · intro a
      simpa [one] using a x.index (by simp [Cohen.supp, one])
    · intro eq i hi
      by_cases e : i = x.index
      · simp [one,e,eq]
      · simp [Cohen.supp,one,e] at hi
  let D := {n : ℕ | b.pred x.index x.side x.height γ n = x.number}
  let w := {p : Cohen I ℕ × ℕ | p ∈ u ×ˢ D ∧ join p.1 (one p.2) ≤ one p.2}
  have sc : w.Countable := (small.prod (to_countable D)).mono fun _ h => h.1
  refine ⟨(fun p => join p.1 (one p.2)) '' w, sc.image _, ?_⟩
  intro h
  constructor
  · rintro ⟨side, num⟩
    obtain ⟨p,hp,hp'⟩ := (read h).mp side
    have hd : b.level γ h x.index ∈ D := by
      change b.pred _ _ _ _ _ = _
      rw [← side, b.coherent _ _ _ _ ht ge, num]
    obtain ⟨sub, ok⟩ := (matches_pair p _ _).mp ⟨hp', (hit _ h).mpr rfl⟩
    exact ⟨_,⟨(p,_),⟨⟨hp,hd⟩,sub⟩,rfl⟩,ok⟩
  · rintro ⟨_,⟨⟨p,n⟩,⟨⟨hp,hd⟩,sub⟩,rfl⟩,ok⟩
    obtain ⟨hp', hn⟩ := (matches_pair p (one n) _).mpr ⟨sub,ok⟩
    have side : b.side h x.index = x.side := (read h).mpr ⟨p,hp,hp'⟩
    refine ⟨side, ?_⟩
    rw [← b.coherent h x.index x.height γ ht ge, side, ← (hit n h).mp hn]
    exact hd

theorem decide (d : Decision I) (above : b.Above d)
    (known : ∀ t ∈ d.terms, ∀ x ∈ t, Readable b.level {h | b.side h x.index = x.side}) :
    Readable b.level (b.event d) := by
  let _ := d.small.to_subtype
  apply Readable.some_of_countable (fun t : d.terms => {h | ∀ x ∈ t.val, h ∈ b.accepts x})
  intro t
  exact Readable.every_finite b.accepts t.val.finite_toSet fun x hx =>
    b.test x (above _ t.property _ hx) (known _ t.property _ hx)

variable [LinearOrder I] [WellFoundedLT I]

/-- Both halves of each deciding antichain refer only to earlier coordinates. -/
structure Earlier (b : Branches I H) where
  dec : I → Bool → Decision I
  above : ∀ i v, b.Above (dec i v)
  prior : ∀ i v, ∀ t ∈ (dec i v).terms, ∀ x ∈ t, x.index < i
  exact_side : ∀ i v, {h | b.side h i = v} = b.event (dec i v)

theorem sides (e : b.Earlier) (i : I) (v : Bool) :
    Readable b.level {h | b.side h i = v} := by
  induction i using (wellFounded_lt (α := I)).induction generalizing v with
  | h i ih =>
    rw [e.exact_side]
    exact b.decide _ (e.above i v) fun t ht x hx => ih _ (e.prior i v t ht x hx) _

theorem bit (e : b.Earlier) (d : Decision I) (above : b.Above d) :
    Readable b.level (b.event d) :=
  b.decide d above fun _ _ _ _ => b.sides e _ _

/-- At every sufficiently high level a single countable Cohen name reads
all bits correctly at once. No relation between different level generics is
used beyond the individual predecessor maps. -/
theorem reconstruct (e : b.Earlier) (d : ℕ → Decision I) (above : ∀ n, b.Above (d n)) :
    ∃ δ : Mu, b.start ≤ δ ∧ ∀ γ ≥ δ,
      ∃ u : Recipe (Cohen I ℕ), u.Countable ∧
        ∀ h n, h ∈ b.event (d n) ↔ ∃ p, (n,p) ∈ u ∧ Matches p (b.level γ h) := by
  have h (n) := b.bit e (d n) (above n)
  unfold Readable at h
  choose bound name using h
  obtain ⟨δ, big⟩ := bound_mu ((countable_range bound).insert b.start)
  refine ⟨δ, (big _ (mem_insert _ _)).le, ?_⟩
  intro γ ge
  choose u small read using fun n => name n γ
    ((big _ (Or.inr (mem_range_self n))).le.trans ge)
  let w : Recipe (Cohen I ℕ) := {x | x.2 ∈ u x.1}
  refine ⟨w, ?_, fun h n => read n h⟩
  have sc : (⋃ n, Prod.mk n '' u n).Countable :=
    countable_iUnion fun n => (small n).image _
  apply sc.mono
  intro x hx
  apply mem_iUnion.mpr
  exact ⟨x.1, x.2, hx, rfl⟩

end Branches
end Continuum.LevelReading
