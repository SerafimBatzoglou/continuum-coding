module

public import Continuum.Test
public import Mathlib.Data.Set.Card

/-!
# The finite forcing Q, Sections 6.1 and 6.4

The label is a function of the unordered set. Values off the triples do
not affect the order. A true bit is always inside the stated rectangle.
Stronger conditions are smaller.
-/

@[expose] public section

namespace Continuum

variable {V : Type*}

@[ext]
structure Q (L : Set V → RealCode) where
  supp : Set V
  finite : supp.Finite
  len : ℕ
  bit : V → ℕ → Prop
  inside : ∀ {v n}, bit v n → v ∈ supp ∧ n < len

namespace Q
variable {L : Set V → RealCode} {p q r : Q L}

def Hit (p : Q L) (s : Set V) (n : ℕ) := ∀ v ∈ s, p.bit v n

structure Ext (q p : Q L) : Prop where
  sub : p.supp ⊆ q.supp
  longer : p.len ≤ q.len
  same : ∀ v ∈ p.supp, ∀ n < p.len, q.bit v n ↔ p.bit v n
  allowed : ∀ s : Set V, s.ncard = 3 → s ⊆ p.supp → ∀ n, p.len ≤ n →
    Hit q s n → (Cantor.unpair n).1 ∈ L s

theorem bit_of_ext (h : Ext q p) {v n} (hb : p.bit v n) : q.bit v n :=
  (h.same v (p.inside hb).1 n (p.inside hb).2).mpr hb

theorem no_late_hit (p : Q L) {s : Set V} {n : ℕ} (hs : s.ncard = 3) (hn : p.len ≤ n) :
    ¬ p.Hit s n := by
  intro h
  obtain ⟨x, y, z, _, _, _, rfl⟩ := Set.ncard_eq_three.mp hs
  exact hn.not_gt (p.inside (h x (by simp))).2

instance : PartialOrder (Q L) where
  le := Ext
  le_refl p := ⟨Set.Subset.rfl, le_rfl, fun _ _ _ _ => Iff.rfl,
    fun _ hs _ _ hn hit => (p.no_late_hit hs hn hit).elim⟩
  le_trans r q p h k := by
    refine ⟨k.sub.trans h.sub, k.longer.trans h.longer, ?_, ?_⟩
    · intro v hv n hn
      exact (h.same v (k.sub hv) n (lt_of_lt_of_le hn k.longer)).trans (k.same v hv n hn)
    · intro s hs sub n hn hit
      rcases lt_or_ge n q.len with lt | ge
      · exact k.allowed s hs sub n hn
          (fun v hv => (h.same _ (k.sub (sub hv)) n lt).mp (hit _ hv))
      · exact h.allowed s hs (sub.trans k.sub) n ge hit
  le_antisymm p q h k := by
    apply Q.ext (Set.Subset.antisymm k.sub h.sub) (le_antisymm k.longer h.longer)
    funext v n
    exact propext ⟨bit_of_ext k, bit_of_ext h⟩

instance : OrderTop (Q L) where
  top := ⟨∅, Set.finite_empty, 0, fun _ _ => False, by simp⟩
  le_top p := by
    refine ⟨Set.empty_subset _, Nat.zero_le _, fun _ hv => False.elim hv, ?_⟩
    intro s hs sub
    have he : s = ∅ := Set.eq_empty_of_subset_empty sub
    simp [he] at hs

theorem keeps (h : q ≤ p) {v n} (hb : p.bit v n) : q.bit v n := bit_of_ext h hb

theorem keeps_hit (h : q ≤ p) {s : Set V} {n} (hb : p.Hit s n) : q.Hit s n :=
  fun v hv => keeps h (hb v hv)

/-- Length and membership requirements can be met together by padding with zeros. -/
theorem pad (p : Q L) (s : Set V) (hs : s.Finite) (k : ℕ) :
    ∃ q ≤ p, s ⊆ q.supp ∧ k ≤ q.len := by
  let q : Q L := ⟨p.supp ∪ s, p.finite.union hs, max p.len k, p.bit, fun hb =>
    ⟨Or.inl (p.inside hb).1, lt_of_lt_of_le (p.inside hb).2 (le_max_left _ _)⟩⟩
  exact ⟨q, ⟨Set.subset_union_left, le_max_left _ _, fun _ _ _ _ => Iff.rfl,
    fun _ hs' _ _ hn hit => (p.no_late_hit hs' hn hit).elim⟩,
    Set.subset_union_right, le_max_right _ _⟩

/-- Insert ones at exactly three vertices in a fresh position. -/
theorem mark (p : Q L) {s : Set V} (hs : s.ncard = 3) {m : ℕ} (hm : m ∈ L s)
    (cut : ℕ) : ∃ q ≤ p, ∃ k ≥ cut, q.Hit s (Cantor.pair m k) := by
  let k := max p.len cut
  let n := Cantor.pair m k
  have late : p.len ≤ n := (le_max_left _ _).trans (Cantor.right_le_pair m k)
  have fs : s.Finite := Set.finite_of_ncard_ne_zero (by omega)
  let q : Q L := {
    supp := p.supp ∪ s
    finite := p.finite.union fs
    len := n+1
    bit v i := p.bit v i ∨ (v ∈ s ∧ i = n)
    inside := by
      rintro v i (h | ⟨hv, rfl⟩)
      · exact ⟨Or.inl (p.inside h).1, by have := (p.inside h).2; omega⟩
      · exact ⟨Or.inr hv, Nat.lt_succ_self _⟩ }
  refine ⟨q, ?_, k, le_max_right _ _, fun v hv => Or.inr ⟨hv, rfl⟩⟩
  refine ⟨Set.subset_union_left, late.trans (Nat.le_succ _), ?_, ?_⟩
  · intro v hv i hi
    exact ⟨fun h => Or.resolve_right h (fun h' => by have : i = n := h'.2; omega), Or.inl⟩
  · intro t ht sub i hi hit
    have fresh (v) (hv : v ∈ t) : v ∈ s ∧ i = n :=
      (hit v hv).resolve_left (fun h => hi.not_gt (p.inside h).2)
    have eq := Set.eq_of_subset_of_ncard_le (s := t) (t := s)
      (fun _ hv => (fresh _ hv).1) (by omega) fs
    obtain ⟨x, y, z, _, _, _, he⟩ := Set.ncard_eq_three.mp ht
    have ein := (fresh x (by rw [he]; simp)).2
    rw [eq, ein]
    simpa [n]

/-- For an absent bit, densely there is a permanent cutoff for all stronger
conditions. This is uniform over the entire tail of that column. -/
theorem exclude (p : Q L) {s : Set V} (hs : s.ncard = 3) {m : ℕ} (hm : m ∉ L s) :
    ∃ q ≤ p, ∀ r ≤ q, ∀ k ≥ q.len, ¬ r.Hit s (Cantor.pair m k) := by
  obtain ⟨q, hq, sub, _⟩ := pad p s (Set.finite_of_ncard_ne_zero (by omega)) 0
  refine ⟨q, hq, ?_⟩
  intro r hr k hk hit
  have h := Ext.allowed hr s hs sub _ (hk.trans (Cantor.right_le_pair m k)) hit
  exact hm (by simpa using h)

/-- Restriction leaves the common length intact, including on empty support. -/
def restrict (p : Q L) (S : Set V) : Q L where
  supp := p.supp ∩ S
  finite := p.finite.inter_of_left S
  len := p.len
  bit v n := p.bit v n ∧ v ∈ S
  inside h := ⟨⟨(p.inside h.1).1, h.2⟩, (p.inside h.1).2⟩

theorem le_restrict (p : Q L) (S : Set V) : p ≤ p.restrict S := by
  exact ⟨Set.inter_subset_left, le_rfl, fun _ hv _ _ => ⟨fun h => ⟨h, hv.2⟩, And.left⟩,
    fun _ hs _ _ hn hit => (p.no_late_hit hs hn hit).elim⟩

theorem restrict_mono (S : Set V) (h : q ≤ p) : q.restrict S ≤ p.restrict S := by
  refine ⟨fun _ hv => ⟨Ext.sub h hv.1, hv.2⟩, (show p.len ≤ q.len from Ext.longer h), ?_, ?_⟩
  · intro v hv n hn
    exact and_congr_left' (Ext.same h v hv.1 n hn)
  · intro s hs sub n hn hit
    exact Ext.allowed h s hs (sub.trans Set.inter_subset_left) n hn
      (fun v hv => (hit v hv).1)

/-- This simultaneously handles complete restriction and the use of
a fresh petal over a common root. Only the overlap needs to lie in S. -/
theorem merge_spec {S : Set V} (h : q ≤ p.restrict S) (overlap : p.supp ∩ q.supp ⊆ S) :
    ∃ r : Q L, r ≤ p ∧ r ≤ q ∧ r.supp = p.supp ∪ q.supp ∧ r.len = q.len ∧
      ∀ v n, r.bit v n ↔ p.bit v n ∨ q.bit v n := by
  have le : p.len ≤ q.len := Ext.longer (p := p.restrict S) h
  let r : Q L := {
    supp := p.supp ∪ q.supp
    finite := p.finite.union q.finite
    len := q.len
    bit v n := p.bit v n ∨ q.bit v n
    inside := by
      rintro v n (hb | hb)
      · exact ⟨Or.inl (p.inside hb).1, lt_of_lt_of_le (p.inside hb).2 le⟩
      · exact ⟨Or.inr (q.inside hb).1, (q.inside hb).2⟩ }
  refine ⟨r, ⟨Set.subset_union_left, le, ?_, ?_⟩,
    ⟨Set.subset_union_right, le_rfl, ?_, ?_⟩, rfl, rfl, fun _ _ => Iff.rfl⟩
  · intro v hv n hn
    refine ⟨fun e => ?_, Or.inl⟩
    rcases e with b | b
    · exact b
    · have insideS := overlap ⟨hv, (q.inside b).1⟩
      exact ((Ext.same h v ⟨hv, insideS⟩ n hn).mp b).1
  · intro s hs sub n hn hit
    have allq : q.Hit s n := fun v hv =>
      (hit v hv).resolve_left (fun hb => hn.not_gt (p.inside hb).2)
    exact Ext.allowed h s hs (fun v hv => ⟨sub hv, overlap ⟨sub hv, (q.inside (allq v hv)).1⟩⟩)
      n hn allq
  · intro v hv n hn
    refine ⟨fun e => ?_, Or.inr⟩
    rcases e with b | b
    · exact keeps h (show (p.restrict S).bit v n from ⟨b, overlap ⟨(p.inside b).1, hv⟩⟩)
    · exact b
  · intro s hs sub n hn hit
    exact (r.no_late_hit hs hn hit).elim

theorem merge {S : Set V} (h : q ≤ p.restrict S) (overlap : p.supp ∩ q.supp ⊆ S) :
    ∃ r : Q L, r ≤ p ∧ r ≤ q ∧ r.supp = p.supp ∪ q.supp := by
  obtain ⟨r, rp, rq, eq, _⟩ := merge_spec h overlap
  exact ⟨r, rp, rq, eq⟩

theorem lift_exact {S : Set V} (h : q ≤ p.restrict S) (sub : q.supp ⊆ S) :
    ∃ r ≤ p, r.restrict S = q := by
  obtain ⟨r, rp, rq, eq, len, bits⟩ := merge_spec h (fun _ hv => sub hv.2)
  refine ⟨r, rp, Q.ext ?_ len ?_⟩
  · change r.supp ∩ S = q.supp
    rw [eq]
    exact Set.Subset.antisymm (fun v hv => hv.1.elim
      (fun a => h.sub ⟨a, hv.2⟩) id) (fun v hv => ⟨Or.inr hv, sub hv⟩)
  · funext v n
    apply propext
    change r.bit v n ∧ v ∈ S ↔ q.bit v n
    rw [bits]
    exact ⟨fun hv => hv.1.elim
      (fun a => keeps h (show (p.restrict S).bit v n from ⟨a, hv.2⟩)) id,
      fun hb => ⟨Or.inr hb, sub (q.inside hb).1⟩⟩

theorem complete {S : Set V} (h : q ≤ p.restrict S) (sub : q.supp ⊆ S) :
    ∃ r : Q L, r ≤ p ∧ r ≤ q := by
  obtain ⟨r, rp, rq, _⟩ := merge h (fun _ hv => sub hv.2)
  exact ⟨r, rp, rq⟩

theorem compatible_over_root {S : Set V} (same : q.restrict S = p.restrict S)
    (overlap : p.supp ∩ q.supp ⊆ S) : ∃ r : Q L, r ≤ p ∧ r ≤ q := by
  have h : q ≤ p.restrict S := same ▸ q.le_restrict S
  obtain ⟨r, hp, hq, _⟩ := merge h overlap
  exact ⟨r, hp, hq⟩

/-- A condition already containing the bit continues to have it on
every extension. This is its regular open truth value. -/
def bitValue (p : Q L) (v : V) (n : ℕ) : Prop :=
  ∀ q ≤ p, ∃ r ≤ q, r.bit v n

theorem enters {v n} (hb : p.bit v n) : p.bitValue v n :=
  fun q h => ⟨q, le_rfl, keeps h hb⟩

theorem bitValue_mono {v n} (h : q ≤ p) (hb : p.bitValue v n) : q.bitValue v n :=
  fun r hr => hb r (le_trans hr h)

/-- The all-ones requirements for three vertices can be met together. -/
theorem realize {s : Set V} (hs : s.ncard = 3) {n : ℕ}
    (h : ∀ v ∈ s, p.bitValue v n) : ∃ q ≤ p, q.Hit s n := by
  obtain ⟨x, y, z, _, _, _, rfl⟩ := Set.ncard_eq_three.mp hs
  obtain ⟨a, ha, ax⟩ := h x (by simp) p le_rfl
  obtain ⟨b, hb, by'⟩ := h y (by simp) a ha
  obtain ⟨c, hc, cz⟩ := h z (by simp) b (hb.trans ha)
  refine ⟨c, hc.trans (hb.trans ha), ?_⟩
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl
  · exact keeps (hc.trans hb) ax
  · exact keeps hc by'
  · exact cz

/-- For each cutoff the set of conditions giving a later common one in
column m is dense below p. This is the forcing interpretation of the
infinite-intersection test using the regular open coefficients above. -/
def column (p : Q L) (s : Set V) (m : ℕ) : Prop :=
  ∀ cut : ℕ, ∀ q ≤ p, ∃ r ≤ q, ∃ k ≥ cut, ∀ v ∈ s, r.bitValue v (Cantor.pair m k)

/-- Each column has the prescribed truth value on every cone. -/
theorem column_iff (p : Q L) {s : Set V} (hs : s.ncard = 3) (m : ℕ) :
    p.column s m ↔ m ∈ L s := by
  constructor
  · intro hc
    by_contra hm
    obtain ⟨q, hq, never⟩ := exclude p hs hm
    obtain ⟨r, hr, k, hk, hv⟩ := hc q.len q hq
    obtain ⟨u, hu, hit⟩ := realize hs hv
    exact never u (hu.trans hr) k hk hit
  · intro hm cut q _
    obtain ⟨r, hr, k, hk, hit⟩ := mark q hs hm cut
    exact ⟨r, hr, k, hk, fun v hv => enters (hit v hv)⟩

end Q
end Continuum
