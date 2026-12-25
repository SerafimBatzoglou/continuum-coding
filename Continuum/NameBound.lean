module

public import Continuum.Chart
public import Continuum.Recipes

/-! # Simultaneous thinning of countable names in the three factors -/

@[expose] public section
namespace Continuum
open Cardinal Set Function
variable {I J V X Y : Type} {L : Set V → RealCode}

theorem Chart.Aligned.sub {c : Chart I V} {t : V → Mu} {z : V → Mu → Mu} {δ : Mu}
    (h : c.Aligned t z δ) (f : J ↪ I) : (c.sub f).Aligned t z δ := by
  constructor
  · intro i j x
    erw [single_sub, single_sub]
    exact h.tags _ _ _
  · intro i j x ν hν
    erw [single_sub, single_sub]
    exact h.common _ _ _ _ hν
  · intro i x y ne
    erw [single_sub, single_sub]
    exact h.diff _ _ _ ne

theorem Chart.single_eq (c : Chart I V) (f : J ↪ I) (i : J) :
    (c.sub f).single i = c.single (f i) := by
  ext x
  exact c.single_sub f i x

structure Numbering (I V X Y : Type) where
  q : Chart I V
  a : Chart I X
  b : Chart I Y

namespace Numbering
variable (c : Numbering I V X Y)

def sub (f : J ↪ I) : Numbering J V X Y := ⟨c.q.sub f, c.a.sub f, c.b.sub f⟩

/-- Raw descriptions do not depend on the induced labels. The temporary
empty label is only used for the type of a finite string description. -/
abbrev Raw := Level (fun _ : Set c.q.Single => ∅) c.a.Single c.b.Single

noncomputable def expand (L : Set V → RealCode) (i : I) (u : Recipe c.Raw) : Recipe (Level L X Y) :=
  Recipe.move (Level.push L (c.q.single i) (c.a.single i) (c.b.single i)) u

def number (i : I) (u : Recipe (Level L X Y)) : Recipe c.Raw :=
  Recipe.move (Level.pull _ (c.q.single i) (c.a.single i) (c.b.single i)) u

theorem expand_sub (f : J ↪ I) (i : J) (u : Recipe c.Raw) :
    (c.sub f).expand L i u = c.expand L (f i) u := by
  unfold expand sub
  dsimp only
  erw [Chart.single_eq, Chart.single_eq, Chart.single_eq]
  rfl

def Covers (n : I → Recipe (Level L X Y)) : Prop :=
  ∀ i m p, (m,p) ∈ n i → p.1.1.supp ⊆ range (c.q.single i) ∧
    p.1.2.supp ⊆ range (c.a.single i) ∧ p.2.supp ⊆ range (c.b.single i)

theorem Covers.sub {c : Numbering I V X Y} {n : I → Recipe (Level L X Y)}
    (h : c.Covers n) (f : J ↪ I) : (c.sub f).Covers (n ∘ f) := by
  intro i m p hm
  unfold Numbering.sub
  dsimp only
  erw [Chart.single_eq, Chart.single_eq, Chart.single_eq]
  exact h (f i) m p hm

theorem recover {n : I → Recipe (Level L X Y)} (h : c.Covers n) (i : I) :
    c.expand L i (c.number i (n i)) = n i := by
  apply Recipe.move_undo
  intro m p mem
  obtain ⟨v,x,y⟩ := h i m p mem
  exact Level.push_pull _ _ _ _ _ v x y

theorem cover (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (big : ℵ₁ < #I)
    (n : I → Recipe (Level L X Y)) (small : ∀ i, (n i).Countable) :
    ∃ (J : Type) (f : J ↪ I) (c : Numbering J V X Y), ℵ₁ < #J ∧ c.Covers (n ∘ f) := by
  let s (i : I) := ⋃ p : n i, p.val.2.1.1.supp
  let t (i : I) := ⋃ p : n i, p.val.2.1.2.supp
  let u (i : I) := ⋃ p : n i, p.val.2.2.supp
  have sc (i) : (s i).Countable := by
    let _ := (small i).to_subtype
    exact countable_iUnion fun p => p.val.2.1.1.finite.countable
  have tc (i) : (t i).Countable := by
    let _ := (small i).to_subtype
    exact countable_iUnion fun p => p.val.2.1.2.fin.countable
  have uc (i) : (u i).Countable := by
    let _ := (small i).to_subtype
    exact countable_iUnion fun p => p.val.2.2.fin.countable
  obtain ⟨J, f, q, bj, hq⟩ := Chart.thin ch big s sc
  obtain ⟨K, g, a, bk, ha⟩ := Chart.thin ch bj (t ∘ f) fun j => tc _
  obtain ⟨M, e, b, bm, hb⟩ := Chart.thin ch bk (u ∘ f ∘ g) fun k => uc _
  let c : Numbering M V X Y := ⟨q.sub (e.trans g), a.sub e, b⟩
  refine ⟨M, (e.trans g).trans f, c, bm, ?_⟩
  intro i m p mem
  dsimp only [c]
  erw [Chart.single_eq, Chart.single_eq, hq, ha, hb]
  let x : n (f (g (e i))) := ⟨(m,p), mem⟩
  exact ⟨fun _ h => mem_iUnion.mpr ⟨x,h⟩, fun _ h => mem_iUnion.mpr ⟨x,h⟩,
    fun _ h => mem_iUnion.mpr ⟨x,h⟩⟩

/-- All three sorts of coordinate, one numbering for the names at every
bit, and one separating height for the splitting functions. -/
theorem thin (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (big : ℵ₁ < #I)
    (n : I → Recipe (Level L X Y)) (small : ∀ i, (n i).Countable)
    (tag : V → Mu) (z : V → Mu → Mu) (inj : Injective z) :
    ∃ (J : Type) (f : J ↪ I) (c : Numbering J V X Y) (u : Recipe c.Raw) (δ : Mu),
      ℵ₁ < #J ∧ c.q.Aligned tag z δ ∧ ∀ i, c.expand L i u = n (f i) := by
  obtain ⟨J,f,c,bj,hc⟩ := cover ch big n small
  obtain ⟨K,g,δ,bk,hδ⟩ := c.q.align ch bj tag z inj
  let d := c.sub g
  let description (k : K) := d.number k (n (f (g k)))
  have sz : #(Recipe d.Raw) ≤ ℵ₁ := by
    unfold Recipe
    rw [mk_set, ← ch]
    exact power_le_power_left two_ne_zero mk_le_aleph0
  obtain ⟨t, _, large, same⟩ := Delta.thin aleph0_lt_aleph_one.le (univ : Set K)
    (by rwa [mk_univ]) description sz
  obtain ⟨k,hk⟩ : t.Nonempty := by
    by_contra! h
    simp [h] at large
  let e : t ↪ K := Embedding.subtype _
  refine ⟨t, (e.trans g).trans f, d.sub e, description k, δ, large, hδ.sub e, ?_⟩
  intro i
  rw [expand_sub, same _ hk _ i.property]
  exact d.recover (hc.sub g) (e i)

abbrev Local (l : Set c.q.Triple → RealCode) := Level l c.a.Triple c.b.Triple

noncomputable def atPlace (l : Set c.q.Triple → RealCode) (k : Fin 3) (u : Recipe c.Raw) :
    Recipe (c.Local l) :=
  Recipe.move (Level.push l (c.q.place k) (c.a.place k) (c.b.place k)) u

theorem move_place (L : Set V → RealCode) (l : Set c.q.Triple → RealCode)
    (a : Fin 3 ↪ I) (k : Fin 3) (u : Recipe c.Raw) :
    Recipe.move (Level.push L (c.q.triple a) (c.a.triple a) (c.b.triple a)) (c.atPlace l k u)
      = c.expand L (a k) u := by
  have eq {W : Type} (d : Chart I W) :
      (d.place k).trans (d.triple a) = d.single (a k) := by
    ext x
    exact d.triple_place a k x
  unfold atPlace expand
  rw [Recipe.move_move]
  congr 1
  funext p
  simp only [comp_apply, Level.push_push, eq]

theorem read_place {l : Set c.q.Triple → RealCode}
    {a : Fin 3 ↪ I} (ok : Q.Preserves l L (c.q.triple a)) (k : Fin 3) (u : Recipe c.Raw) :
    Recipe.read (c.expand L (a k) u) =
      (Recipe.read (c.atPlace l k u)).along
        (Level.projection ok (c.a.triple a) (c.b.triple a)) := by
  rw [← c.move_place L l a k u]
  exact Recipe.level_read _ ok _ _ _

/-- The positive assertion that the common column real has a specified
ordinal value on a cone. No enumeration exists in case of an invalid code. -/
def HasValue (n : I → Recipe (Level L X Y)) (a : Fin 3 ↪ I) (ν : Mu) : Prop :=
  ∃ p : Level L X Y, Nonempty (Bits.Enumeration
    (Bits.common (Recipe.read (n (a 0))) (Recipe.read (n (a 1))) (Recipe.read (n (a 2))))
    (Projection.id _) p ν)

theorem uniform {tag : V → Mu} {z : V → Mu → Mu} {δ : Mu}
    (h : c.q.Aligned tag z δ) (inj : Injective z) (u : Recipe c.Raw) :
    ∃ β : Mu, Labels.zero < β ∧ ∀ a : Fin 3 ↪ I, c.q.Good tag z a →
      ∀ ν, HasValue (fun i => c.expand (Labels.label tag z) i u) a ν → ν < β := by
  by_cases ex : ∃ a, c.q.Good tag z a
  · obtain ⟨a, ga⟩ := ex
    let L := Labels.label tag z
    let l (s : Set c.q.Triple) := L (c.q.triple a '' s)
    let x (k : Fin 3) := Recipe.read (c.atPlace l k u)
    obtain ⟨β, pos, bound⟩ := Level.uniform_bound (L := L) (X := X) (Y := Y)
      (x 0) (x 1) (x 2)
    refine ⟨β, pos, ?_⟩
    rintro b gb ν ⟨p, ⟨enum⟩⟩
    have ok : Q.Preserves l L (c.q.triple b) := h.identical inj ga gb
    apply bound _ ok (c.a.triple b) (c.b.triple b) p ν
    change Bits.Enumeration (Bits.common (Recipe.read (c.expand L (b 0) u))
      (Recipe.read (c.expand L (b 1) u)) (Recipe.read (c.expand L (b 2) u)))
      _ p ν at enum
    rw [c.read_place ok 0, c.read_place ok 1, c.read_place ok 2] at enum
    exact enum
  · obtain ⟨β, hβ⟩ := bound_mu (countable_singleton Labels.zero)
    exact ⟨β, hβ _ (mem_singleton _), fun a ga => (ex ⟨a,ga⟩).elim⟩

/-- Uniform bound lemma, for arbitrary countable positive names. The
witness for HasValue may be a name in the entire three-factor product. -/
theorem delta (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (big : ℵ₁ < #I)
    (tag : V → Mu) (z : V → Mu → Mu) (inj : Injective z)
    (n : I → Recipe (Level (Labels.label tag z) X Y)) (small : ∀ i, (n i).Countable) :
    ∃ (J : Type) (f : J ↪ I) (c : Chart J V) (β : Mu), ℵ₁ < #J ∧ Labels.zero < β ∧
      (∀ i j l, tag (c.list i l) = tag (c.list j l)) ∧
      ∀ a : Fin 3 ↪ J, c.Good tag z a → ∀ ν, HasValue (n ∘ f) a ν → ν < β := by
  obtain ⟨J,f,c,u,δ,large,h,eq⟩ := thin ch big n small tag z inj
  obtain ⟨β,pos,bound⟩ := c.uniform h inj u
  refine ⟨J,f,c.q,β,large,pos,fun i j l => h.tags i j (.inr l),?_⟩
  have e : (fun i => c.expand (Labels.label tag z) i u) = n ∘ f := funext eq
  rwa [e] at bound

end Numbering
end Continuum
