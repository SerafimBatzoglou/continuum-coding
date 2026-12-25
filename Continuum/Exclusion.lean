module

public import Continuum.NameBound

/-!
# Exclusion after the bound has been chosen

A choice of indices is made separately in each infinite row. There is no
requirement that one condition decide a whole countable copy. The height
used for the colors need not be the height used for the real names.
-/

@[expose] public section
namespace Continuum.Exclusion
open Cardinal Set Tags Presentation Function

variable {V I J X Y P : Type} {j : Mu}

def triple (x y w : I) (d : Distinct x y w) : Fin 3 ↪ I where
  toFun k := if k = 0 then x else if k = 1 then y else w
  inj' := by
    intro k l eq
    have a : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    have b : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    unfold Distinct at d
    rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;> simp_all [Ne.symm]

/-- The conclusion needed in N of the missing-tag construction. -/
def Supplies (j : Mu) (tag : V → Mu) (z : V → Mu → Mu) : Prop :=
  ∀ (J : Type) (c : Chart J V), ℵ₁ < #J →
    (∀ i k l, tag (c.list i l) = tag (c.list k l)) →
    ∃ Y : (Slot j × ℕ) ↪ J, ∀ b b₁ b₂, K (rep j) b b₁ b₂ →
      ∀ n m k l, Free (G (tag (c.list (Y (b,n)) l))) z
        (c.list (Y (b,n)) l) (c.list (Y (b₁,m)) l) (c.list (Y (b₂,k)) l)

def Below {L : Set V → RealCode} (n : I → Recipe (Level L X Y)) (β : Mu) : Triples I :=
  fun x y w => ∀ (p : Level L X Y) (ν : Mu),
    Bits.Enumeration (Bits.common (Recipe.read (n x)) (Recipe.read (n y)) (Recipe.read (n w)))
      (Projection.id _) p ν → ν < β

/-- Every large further subfamily supplies rows with all cross-edges low. -/
def Rows (j : Mu) (low : Triples I) : Prop :=
  ∀ (J : Type) (f : J ↪ I), ℵ₁ < #J →
    ∃ Y : (Slot j × ℕ) ↪ J, ∀ b b₁ b₂, K (rep j) b b₁ b₂ →
      ∀ n m k, low (f (Y (b,n))) (f (Y (b₁,m))) (f (Y (b₂,k)))

theorem rows {tag : V → Mu} {z : V → Mu → Mu}
    (groups : Supplies j tag z) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (big : ℵ₁ < #I) (inj : Injective z)
    (n : I → Recipe (Level (Labels.label tag z) X Y)) (small : ∀ i, (n i).Countable) :
    ∃ (J : Type) (f : J ↪ I) (β : Mu), ℵ₁ < #J ∧ Labels.zero < β ∧
      Rows j (Below (n ∘ f) β) := by
  obtain ⟨J, f, c, β, large, pos, tags, bound⟩ := Numbering.delta ch big tag z inj n small
  refine ⟨J, f, β, large, pos, ?_⟩
  intro U g sz
  obtain ⟨Y, free⟩ := groups U (c.sub g) sz fun i k l => tags (g i) (g k) l
  refine ⟨Y, ?_⟩
  intro b b₁ b₂ edge u v w p ν enum
  obtain ⟨h₁,h₂,h₃⟩ := Hub.proper _ _ _ _ edge
  have d : Distinct (g (Y (b,u))) (g (Y (b₁,v))) (g (Y (b₂,w))) :=
    ⟨g.injective.ne (Y.injective.ne (fun e => h₁ (congrArg Prod.fst e))),
     g.injective.ne (Y.injective.ne (fun e => h₂ (congrArg Prod.fst e))),
     g.injective.ne (Y.injective.ne (fun e => h₃ (congrArg Prod.fst e)))⟩
  exact bound (triple _ _ _ d) (fun l => free _ _ _ edge u v w l) ν ⟨p, ⟨enum⟩⟩

variable [Preorder P] {low : Triples I} {d : I → Mu × Mu} {q : I → P}

/-- The pair d records a decided color and a sufficient projection height. -/
structure Schedule (j : Mu) (low : Triples I) (d : I → Mu × Mu) (q : I → P) where
  Y : (Slot j × ℕ) ↪ I
  base : P
  value : Mu × Mu
  same : ∀ b n, d (Y (b,n)) = value
  below : ∀ b n, q (Y (b,n)) ≤ base
  predense : ∀ b, ∀ p ≤ base, ∃ n, Compatible p (q (Y (b,n)))
  cross : ∀ b b₁ b₂, K (rep j) b b₁ b₂ →
    ∀ n m k, low (Y (b,n)) (Y (b₁,m)) (Y (b₂,k))

theorem schedule (big : ℵ₁ < #I) (thin : Thins ℵ₁ P) (rows : Rows j low)
    (d : I → Mu × Mu) (q : I → P) : Nonempty (Schedule j low d q) := by
  have size : #(Mu × Mu) ≤ ℵ₁ := by
    unfold Mu
    rw [mk_prod, lift_id, mk_ord_toType, mul_eq_self aleph0_lt_aleph_one.le]
  obtain ⟨s, _, large, same⟩ := Delta.thin aleph0_lt_aleph_one.le univ
    (by rwa [mk_univ]) d size
  obtain ⟨t, base, sz, below, freq⟩ := thin (fun i : s => q i.val) large
  let f : t ↪ I := (Embedding.subtype _).trans (Embedding.subtype _)
  obtain ⟨Y,cross⟩ := rows t f sz
  let g := Y.trans f
  refine ⟨⟨g, base, d (g (.c,0)), ?_, ?_, ?_, cross⟩⟩
  · exact fun b n => same _ (Y (b,n)).val.property _ (Y (.c,0)).val.property
  · exact fun b n => below _ (Y (b,n)).property
  · intro b p hp
    let seq (n : ℕ) : s := (Y (b,n)).val
    have inj : Injective seq := fun _ _ h => congrArg Prod.snd (Y.injective (Subtype.ext h))
    have sub : range seq ⊆ t := by
      rintro _ ⟨n, rfl⟩
      exact (Y (b,n)).property
    obtain ⟨_, ⟨n,rfl⟩, hit⟩ := freq _ sub (infinite_range_of_injective inj) p hp
    exact ⟨n, hit⟩

namespace Schedule
variable (s : Schedule j low d q)

/-- The least still-possible position can be settled by strengthening. -/
def Select (b : Slot j) (n : ℕ) (p : P) : Prop :=
  p ≤ q (s.Y (b,n)) ∧ ∀ m < n, ¬ Compatible p (q (s.Y (b,m)))

theorem Select.mono {s : Schedule j low d q} {b : Slot j} {n : ℕ} {p r : P}
    (h : s.Select b n p) (le : r ≤ p) : s.Select b n r := by
  refine ⟨le.trans h.1, ?_⟩
  rintro m hm ⟨u,hu,hq⟩
  exact h.2 m hm ⟨u,hu.trans le,hq⟩

theorem Select.unique {s : Schedule j low d q} {b : Slot j} {m n : ℕ} {p : P}
    (h : s.Select b m p) (k : s.Select b n p) : m = n :=
  le_antisymm (le_of_not_gt fun lt => h.2 n lt ⟨p, le_rfl, k.1⟩)
    (le_of_not_gt fun lt => k.2 m lt ⟨p, le_rfl, h.1⟩)

theorem dense (b : Slot j) (p : P) (le : p ≤ s.base) : ∃ u ≤ p, ∃ n, s.Select b n u := by
  classical
  have h := s.predense b p le
  obtain ⟨u, hu, hq⟩ := Nat.find_spec h
  refine ⟨u, hu, Nat.find h, hq, ?_⟩
  rintro m hm ⟨v, hv, vq⟩
  exact Nat.find_min h hm ⟨v, hv.trans hu, vq⟩

/-- Evaluate with the actual color and the actual real sequence. Only the
cone meetings for the separate rows are needed on the color side. -/
theorem realize (g : Set P) (meet : ∀ b, ∃ p ∈ g, ∃ n, s.Select b n p)
    (f : I ↪ Kappa) (color : Kappa → Mu) (x : Kappa → ColumnReal) (β : Mu)
    (color_read : ∀ i, (d i).2 = s.value.2 → ∀ p ∈ g, p ≤ q i → color (f i) = (d i).1)
    (bound : ∀ i k w, low i k w → Test.lowEdges x β (f i) (f k) (f w)) :
    MonoCopy (K (rep j)) (Test.lowEdges x β) color := by
  choose p hp n choose' using meet
  let a (b) := s.Y (b, n b)
  have mono (b) : color (f (a b)) = s.value.1 := by
    have eq : d (a b) = s.value := s.same b (n b)
    exact (color_read _ (congrArg Prod.snd eq) _ (hp b) (choose' b).1).trans
      (congrArg Prod.fst eq)
  exact ⟨f ∘ a, fun _ _ h => congrArg Prod.fst (s.Y.injective (f.injective h)),
    fun b b' => (mono b).trans (mono b').symm,
    fun _ _ _ edge => bound _ _ _ (s.cross _ _ _ edge _ _ _)⟩

end Schedule

theorem level_thins {L : Set V → RealCode} (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    Thins ℵ₁ (Level L X Y) := by
  apply level_product isRegular_aleph_one
  intro T
  rw [← succ_aleph0]
  apply Delta.successor_roots le_rfl
  rw [succ_aleph0, ← ch, ← power_mul, mul_eq_self le_rfl]

/-- First choose a bound for all real names. Only then supply arbitrary
decisions for the corresponding coloring, at arbitrary sufficient heights.
The conclusion gives dense, individually decidable choices of a full copy. -/
theorem after_bound {tag : V → Mu} {z : V → Mu → Mu}
    (groups : Supplies j tag z) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (big : ℵ₁ < #I) (inj : Injective z)
    (n : I → Recipe (Level (Labels.label tag z) X Y)) (small : ∀ i, (n i).Countable) :
    ∃ β : Mu, Labels.zero < β ∧ ∀ (d : I → Mu × Mu)
      (q : I → Level (Labels.label tag z) X Y), Nonempty (Schedule j (Below n β) d q) := by
  obtain ⟨J,f,β,large,pos,h⟩ := rows groups ch big inj n small
  refine ⟨β,pos,fun d q => ?_⟩
  obtain ⟨s⟩ := schedule large (level_thins ch) h (d ∘ f) (q ∘ f)
  exact ⟨⟨s.Y.trans f, s.base, s.value, s.same, s.below, s.predense, s.cross⟩⟩

end Continuum.Exclusion
