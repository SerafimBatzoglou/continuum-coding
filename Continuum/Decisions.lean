module

public import Continuum.Groups

/-! # Decisions below a condition for the missing-tag lemma

The inputs record what a condition decides about membership and individual
coordinates. The result is density in the original partial order. It does
not require a filter meeting every dense set in the ambient universe.
-/

@[expose] public section
namespace Continuum.A
open Cardinal Set Tags Presentation
variable {X V I L : Type} [Countable L]

/-- Simultaneously decide a countable list of ground values. -/
theorem decide_list (p : A X) (D : L → V → A X → Prop)
    (mono : ∀ l v q r, r ≤ q → D l v q → D l v r)
    (dense : ∀ q ≤ p, ∀ l, ∃ r ≤ q, ∃ v, D l v r) :
    ∃ r ≤ p, ∃ f : L → V, ∀ l, D l (f l) r := by
  cases isEmpty_or_nonempty L with
  | inl h => exact ⟨p, le_rfl, isEmptyElim, fun l => isEmptyElim l⟩
  | inr h =>
    obtain ⟨e, he⟩ := exists_surjective_nat L
    let P := {q : A X // q ≤ p}
    have step (n : ℕ) (q : P) : ∃ r : P, r.val ≤ q.val ∧ ∃ v, D (e n) v r.val := by
      obtain ⟨r, le, ex⟩ := dense q.val q.property (e n)
      exact ⟨⟨r, le.trans q.property⟩, le, ex⟩
    choose next spec using step
    let s : ℕ → P := Nat.rec ⟨p, le_rfl⟩ next
    have down : Antitone (fun n => (s n).val) :=
      antitone_nat_of_succ_le fun n => (spec n (s n)).1
    obtain ⟨r, le⟩ := closed _ down
    have read (l : L) : ∃ v, D l v r := by
      obtain ⟨n, rfl⟩ := he l
      obtain ⟨v, hv⟩ := (spec n (s n)).2
      exact ⟨v, mono _ _ _ _ (le (n + 1)) hv⟩
    exact ⟨r, le 0, Classical.skolem.mp read⟩

/-- Local forcing data. A ground cover of size at most ℵ₁ cannot contain
all possible indices on any cone. Distinct positions of the named lists
are forced to be distinct whenever both indices belong. -/
structure Lists (I L V : Type) (p : A (V × Mu)) where
  member : I → A (V × Mu) → Prop
  read : I → L → V → A (V × Mu) → Prop
  mem_mono : ∀ i q r, r ≤ q → member i q → member i r
  read_mono : ∀ i l v q r, r ≤ q → read i l v q → read i l v r
  escape : ∀ q ≤ p, ∀ t : Set I, #t ≤ ℵ₁ → ∃ r ≤ q, ∃ i ∉ t, member i r
  dense : ∀ i q, q ≤ p → member i q → ∀ l, ∃ r ≤ q, ∃ v, read i l v r
  distinct : ∀ q, q ≤ p → ∀ i k, member i q → member k q →
    ∀ l m v, read i l v q → read k m v q → i = k ∧ l = m

namespace Lists
variable {p : A (V × Mu)} (D : Lists I L V p)

def possible (q : A (V × Mu)) : Set I := {i | ∃ r ≤ q, D.member i r}

omit [Countable L] in
theorem large {q} (h : q ≤ p) : ℵ₁ < #(D.possible q) := by
  by_contra! small
  obtain ⟨r, le, i, no, yes⟩ := D.escape q h _ small
  exact no ⟨r, le, yes⟩

theorem decide {q} (h : q ≤ p) (i : D.possible q) :
    ∃ r ≤ q, D.member i.val r ∧ ∃ f : L → V, ∀ l, D.read i.val l (f l) r := by
  obtain ⟨s, le, hs⟩ := i.property
  obtain ⟨r, sub, vals⟩ := decide_list s (D.read i.val) (D.read_mono i.val)
    (fun u hu => D.dense i.val u (hu.trans (le.trans h)) (D.mem_mono i.val _ _ hu hs))
  exact ⟨r, sub.trans le, D.mem_mono _ _ _ sub hs, vals⟩

theorem family {q} (h : q ≤ p) :
    ∃ (s : D.possible q → A (V × Mu)) (f : D.possible q → L → V),
      (∀ i, s i ≤ q) ∧ (∀ i, D.member i.val (s i)) ∧
      (∀ i l, D.read i.val l (f i l) (s i)) ∧
      (∀ i, Function.Injective (f i)) ∧ DisjointDecisions s f := by
  choose s le mem f val using D.decide h
  have inj (i) : Function.Injective (f i) := by
    intro l m eq
    have a := val i l
    rw [eq] at a
    exact (D.distinct _ ((le i).trans h) _ _ (mem i) (mem i) _ _ _ a (val i m)).2
  have sep : DisjointDecisions s f := by
    rintro i k ne ⟨r, hi, hk⟩ l m eq
    have a := val i l
    rw [eq] at a
    exact ne (Subtype.ext (D.distinct r (hi.trans ((le i).trans h)) _ _
      (D.mem_mono _ _ _ hi (mem i)) (D.mem_mono _ _ _ hk (mem k)) _ _ _
      (D.read_mono _ _ _ _ _ hi a) (D.read_mono _ _ _ _ _ hk (val k m))).1)
  exact ⟨s,f,le,mem,val,inj,sep⟩

theorem assign_dense {X : Type} [Countable X] [Nonempty X]
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (write : X → Mu) {q} (h : q ≤ p) :
    ∃ r ≤ q, ∃ (Y : X ↪ I) (v : X → L → V) (ν : Mu),
      (∀ a, D.member (Y a) r) ∧ (∀ a l, D.read (Y a) l (v a l) r) ∧
      (∀ a l δ, δ ≤ ν → (v a l,δ) ∈ r.dom) ∧
      (∀ a b l δ, δ < ν → r.val (v a l,δ) = r.val (v b l,δ)) ∧
      ∀ a l, r.val (v a l,ν) = write a := by
  obtain ⟨s,f,le,mem,val,inj,sep⟩ := D.family h
  obtain ⟨Y,r,ν,sub,dom,eq,fix⟩ := assign ch (D.large h) s f inj sep write
  obtain ⟨a⟩ := ‹Nonempty X›
  exact ⟨r,(sub a).trans (le _),Y.trans (Function.Embedding.subtype _),fun x => f (Y x),ν,
    fun x => D.mem_mono _ _ _ (sub x) (mem _),
    fun x l => D.read_mono _ _ _ _ _ (sub x) (val _ l),dom,eq,fix⟩

theorem groups_dense (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (j : Mu) (tag : L → Mu) (miss : ∀ l, j ≠ tag l) :
    ∀ q ≤ p, ∃ r ≤ q, ∃ (Y : (Slot j × ℕ) ↪ I) (v : Slot j × ℕ → L → V),
      (∀ a, D.member (Y a) r) ∧ (∀ a l, D.read (Y a) l (v a l) r) ∧
      ∀ z : V → Mu → Mu, r.Matches (Function.uncurry z) →
        ∀ b b₁ b₂, K (rep j) b b₁ b₂ → ∀ n m k l,
          Free (G (tag l)) z (v (b,n) l) (v (b₁,m) l) (v (b₂,k) l) := by
  intro q h
  obtain ⟨s,f,le,mem,val,inj,sep⟩ := D.family h
  obtain ⟨Y, r, sub, works⟩ := groups ch (D.large h) s f inj sep j tag miss
  refine ⟨r, (sub (.c,0)).trans (le _), Y.trans (Function.Embedding.subtype _),
    fun a => f (Y a), ?_, ?_, works⟩
  · exact fun a => D.mem_mono _ _ _ (sub a) (mem _)
  · exact fun a l => D.read_mono _ _ _ _ _ (sub a) (val _ l)

end Lists
end Continuum.A
