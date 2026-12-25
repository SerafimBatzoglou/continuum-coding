module

public import Continuum.Delta
public import Continuum.FiniteForcing

/-!
# Knaster and predensity for the finite forcing
Families are indexed. Two indices are allowed to have the same condition.
-/

@[expose] public section

namespace Continuum
open Cardinal Set
variable {I V : Type}

theorem Delta.fresh {s : I → Set V} {r : Set V} {t u : Set I}
    (sys : Delta.System s r t) (sub : u ⊆ t) (inf : u.Infinite)
    {bad : Set V} (fin : bad.Finite) :
    ∃ i ∈ u, s i ∩ bad ⊆ r := by
  by_contra h
  have ex (i : u) : ∃ v : bad, v.val ∈ s i.val ∧ v.val ∉ r := by
    by_contra! no
    refine h ⟨i.val, i.property, ?_⟩
    exact fun x hx => no ⟨x,hx.2⟩ hx.1
  choose f hf using ex
  have inj : Function.Injective f := by
    intro i j e
    apply Subtype.ext
    by_contra ne
    have hm : (f i).val ∈ s j.val := by rw [e]; exact (hf j).1
    exact (hf i).2 (sys.2 _ (sub i.property) _ (sub j.property) ne ⟨(hf i).1, hm⟩)
  let _ := fin.to_subtype
  exact inf (Finite.of_injective f inj)

namespace Q
variable {L : Set V → RealCode}

def Uniform (q : I → Q L) (r : Set V) (t : Set I) (base : Q L) : Prop :=
  Delta.System (fun i => (q i).supp) r t ∧ ∀ i ∈ t, (q i).restrict r = base

open Classical in
noncomputable def trace (r : Set V) (p : Q L) : Σ n, r → Fin n → Bool :=
  ⟨p.len, fun v n => decide (p.bit v n)⟩

theorem trace_eq {p q : Q L} {r : Set V} (pr : r ⊆ p.supp) (qr : r ⊆ q.supp)
    (he : trace r p = trace r q) : p.restrict r = q.restrict r := by
  have len : p.len = q.len := congrArg Sigma.fst he
  have agrees (v : r) (n : ℕ) (hn : n < p.len) : p.bit v n ↔ q.bit v n := by
    let via : (Σ m, r → Fin m → Bool) → Bool := fun a =>
      if h : n < a.1 then a.2 v ⟨n,h⟩ else false
    have hn' : n < q.len := hn.trans_eq len
    have eq := Bool.eq_iff_iff.mp (congrArg via he)
    simpa [via, trace, hn, hn'] using eq
  refine Q.ext (by simp [restrict, inter_eq_self_of_subset_right pr,
    inter_eq_self_of_subset_right qr]) len ?_
  funext v n
  change (p.bit v n ∧ v ∈ r) = (q.bit v n ∧ v ∈ r)
  apply propext
  constructor
  · exact fun h => ⟨(agrees ⟨v,h.2⟩ n (p.inside h.1).2).mp h.1,h.2⟩
  · exact fun h => ⟨(agrees ⟨v,h.2⟩ n ((q.inside h.1).2.trans_eq len.symm)).mpr h.1,h.2⟩

theorem uniformize {τ : Cardinal.{0}} (reg : τ.IsRegular) (few : Delta.FewRoots τ V)
    (q : I → Q L) (big : τ < #I) :
    ∃ (r : Set V) (t : Set I) (base : Q L), τ < #t ∧ Uniform q r t base := by
  obtain ⟨r, t, sys, large⟩ := Delta.large_system reg few (fun i => (q i).supp)
    big fun i => (lt_aleph0_iff_set_finite.mpr (q i).finite).trans_le reg.aleph0_le
  have pos : 0 < τ := aleph0_pos.trans_le reg.aleph0_le
  obtain ⟨i⟩ := mk_ne_zero_iff.mp (pos.trans large).ne'
  have fin := (q i.val).finite.subset (sys.1 i.val i.property)
  let _ := fin.to_subtype
  obtain ⟨u, sub, hu, eq⟩ := Delta.thin reg.aleph0_le t large (fun j => trace r (q j))
    (mk_le_aleph0.trans reg.aleph0_le)
  obtain ⟨j⟩ := mk_ne_zero_iff.mp (pos.trans hu).ne'
  refine ⟨r, u, (q j.val).restrict r, hu, ⟨?_, ?_⟩, ?_⟩
  · exact fun _ hk => sys.1 _ (sub hk)
  · exact fun _ hk _ hl => sys.2 _ (sub hk) _ (sub hl)
  · exact fun _ hk => trace_eq (sys.1 _ (sub hk)) (sys.1 _ (sub j.property))
      (eq _ hk _ j.property)

theorem knaster (q : I → Q L) (big : ℵ₀ < #I) :
    ∃ t : Set I, ℵ₀ < #t ∧ ∀ i ∈ t, ∀ j ∈ t, ∃ p, p ≤ q i ∧ p ≤ q j := by
  obtain ⟨r, t, _, ht, sys, eq⟩ := uniformize isRegular_aleph0 Delta.finite_roots q big
  refine ⟨t, ht, ?_⟩
  intro i hi j hj
  by_cases e : i = j
  · subst j
    exact ⟨q i, le_rfl, le_rfl⟩
  exact compatible_over_root ((eq j hj).trans (eq i hi).symm) (sys.2 i hi j hj e)

/-- Every infinite group of surviving indices is predense below the same
base. Thus infinitely many alternatives for each role suffice. -/
theorem Uniform.predense {q : I → Q L} {r : Set V} {t u : Set I} {base : Q L}
    (h : Uniform q r t base) (sub : u ⊆ t) (inf : u.Infinite) :
    ∀ p ≤ base, ∃ i ∈ u, ∃ w, w ≤ p ∧ w ≤ q i := by
  intro p hp
  obtain ⟨i, hi, fresh⟩ := Delta.fresh h.1 sub inf p.finite
  have le : p ≤ (q i).restrict r := by rw [h.2 i (sub hi)]; exact hp
  obtain ⟨w, wi, wp, _⟩ := merge le fresh
  exact ⟨i,hi,w,wp,wi⟩

end Q
end Continuum
