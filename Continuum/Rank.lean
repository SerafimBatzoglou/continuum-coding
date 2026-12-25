module

public import Continuum.Test
public import Mathlib.SetTheory.Ordinal.Rank

/-!
# Well-founded certificates for omission of a monochromatic copy

Use one tree testing all colors at once by requiring the partial
injection's image to have constant color. The empty sequence bounds all
the nonempty nodes, so its rank plus one suffices uniformly.
-/

@[expose] public section

namespace Continuum
namespace Certificate

open Cardinal Ordinal

/-- Every smaller ordinal occurs as a rank. Selecting a representative for
each yields the size bound without a regularity axiom. -/
theorem rank_card {A : Type} {r : A → A → Prop} [WellFounded r] (a : A) :
    (WellFounded.rank r a).card ≤ #A := by
  let o := WellFounded.rank r a
  have ex (i : o.ToType) : ∃ b, WellFounded.rank r b = typein (LT.lt : o.ToType → o.ToType → Prop) i :=
    WellFounded.mem_range_rank_of_le (a := a) (typein_lt_self i).le
  choose f hf using ex
  have inj : Function.Injective f := by
    intro i j eq
    apply typein_injective (LT.lt : o.ToType → o.ToType → Prop)
    rw [← hf, ← hf, eq]
  exact (mk_toType o).symm.le.trans (mk_le_of_injective inj)

variable {V : Type} (enumV : ℕ ≃ V) (pat : Triples V) (low : Triples Kappa)
variable (color : Kappa → Mu)

structure Valid (s : List Kappa) : Prop where
  inj : ∀ i j, (hi : i < s.length) → (hj : j < s.length) →
    s[i] = s[j] → i = j
  same : ∀ i j, (hi : i < s.length) → (hj : j < s.length) →
    color s[i] = color s[j]
  edges : ∀ i j k, (hi : i < s.length) → (hj : j < s.length) → (hk : k < s.length) →
    pat (enumV i) (enumV j) (enumV k) → low s[i] s[j] s[k]

abbrev Node := {s : List Kappa // Valid enumV pat low color s}

variable {enumV pat low color}

/-- Larger finite maps are below smaller ones. -/
def Extends (u v : Node enumV pat low color) : Prop :=
  v.val.length < u.val.length ∧
    ∀ i, (hi : i < v.val.length) → (hu : i < u.val.length) → u.val[i] = v.val[i]

theorem from_chain (chain : ℕ → Node enumV pat low color)
    (h : ∀ n, Extends (chain (n+1)) (chain n)) : MonoCopy pat low color := by
  have large (n : ℕ) : n ≤ (chain n).val.length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (h n).1)
  let f (i : ℕ) := (chain (i+1)).val[i]'(large (i+1))
  have eq (i n : ℕ) (hi : i < n) :
      (chain n).val[i]'(lt_of_lt_of_le hi (large n)) = f i := by
    induction n, hi using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      exact ((h n).2 i (lt_of_lt_of_le hn (large n)) _).trans ih
  have inj : Function.Injective f := by
    intro i j he
    let n := i+j+1
    have hi : i < n := by unfold n; omega
    have hj : j < n := by unfold n; omega
    exact (chain n).property.inj i j _ _ ((eq i n hi).trans (he.trans (eq j n hj).symm))
  refine ⟨f ∘ enumV.symm, inj.comp enumV.symm.injective, ?_, ?_⟩
  · intro x y
    let i := enumV.symm x
    let j := enumV.symm y
    let n := i+j+1
    change color (f i) = color (f j)
    rw [← eq i n (by unfold n; omega), ← eq j n (by unfold n; omega)]
    exact (chain n).property.same i j _ _
  · intro x y z edge
    let i := enumV.symm x
    let j := enumV.symm y
    let k := enumV.symm z
    let n := i+j+k+1
    change low (f i) (f j) (f k)
    rw [← eq i n (by unfold n; omega), ← eq j n (by unfold n; omega),
      ← eq k n (by unfold n; omega)]
    exact (chain n).property.edges i j k _ _ _ (by simpa [i,j,k])

theorem to_chain (enumV : ℕ ≃ V) (h : MonoCopy pat low color) :
    ∃ chain : ℕ → Node enumV pat low color, ∀ n, Extends (chain (n+1)) (chain n) := by
  obtain ⟨f, inj, mono, he⟩ := h
  let s (n : ℕ) := List.ofFn fun i : Fin n => f (enumV i.val)
  have good (n) : Valid enumV pat low color (s n) := by
    constructor
    · intro i j hi hj eq
      simp only [s, List.getElem_ofFn] at eq
      exact enumV.injective (inj eq)
    · intro i j hi hj
      simp only [s, List.getElem_ofFn]
      exact mono _ _
    · intro i j k hi hj hk edge
      simp only [s, List.getElem_ofFn]
      exact he _ _ _ edge
  refine ⟨fun n => ⟨s n, good n⟩, ?_⟩
  intro n
  constructor
  · simp [s]
  · intro i hi hu
    simp only [s, List.getElem_ofFn]

theorem no_copy_iff_wf (e : ℕ ≃ V) :
    ¬ MonoCopy pat low color ↔ WellFounded (Extends (enumV := e)
      (pat := pat) (low := low) (color := color)) := by
  rw [wellFounded_iff_isEmpty_descending_chain, isEmpty_iff]
  constructor
  · rintro no ⟨chain, h⟩
    exact no (from_chain chain h)
  · intro none copy
    obtain ⟨chain, h⟩ := to_chain e copy
    exact none ⟨chain, h⟩

theorem node_bound : #(Node enumV pat low color) ≤ ℵ_ 2 := by
  refine (mk_subtype_le _).trans ((mk_list_le_max Kappa).trans ?_)
  unfold Kappa
  rw [mk_ord_toType, max_eq_right (aleph0_le_aleph _)]

/-- The rank certificate is bounded by a single ordinal strictly below ω₃. -/
def Ranked (e : ℕ ≃ V) (A : Triples V) (L : Triples Kappa) (k : Kappa → Mu) : Prop :=
  ∃ o : Ordinal.{0}, o < (ℵ_ 3 : Cardinal.{0}).ord ∧
    ∃ r : Node e A L k → Ordinal.{0}, (∀ x, r x < o) ∧
      ∀ x y, Extends x y → r x < r y

theorem no_copy_iff_ranked (e : ℕ ≃ V) :
    ¬ MonoCopy pat low color ↔ Ranked e pat low color := by
  rw [no_copy_iff_wf e]
  constructor
  · intro wf
    let _ := wf
    let bot : Node e pat low color := ⟨[], by constructor <;> simp⟩
    let r := WellFounded.rank (Extends (enumV := e) (pat := pat) (low := low) (color := color))
    have hlt : r bot < (ℵ_ 3 : Cardinal.{0}).ord := by
      apply lt_ord.mpr
      have h23 : (ℵ_ 2 : Cardinal.{0}) < ℵ_ 3 := by
        apply aleph_lt_aleph.mpr
        exact_mod_cast (by decide : (2 : ℕ) < 3)
      exact lt_of_le_of_lt ((rank_card bot).trans node_bound) h23
    refine ⟨Order.succ (r bot), (isSuccLimit_ord (aleph0_le_aleph _)).succ_lt hlt,
      r, ?_, fun _ _ h => WellFounded.rank_lt_of_rel h⟩
    intro x
    apply Order.lt_succ_iff.mpr
    by_cases hx : x.val = []
    · have : x = bot := Subtype.ext hx
      rw [this]
    · have ex : Extends x bot := ⟨List.length_pos_iff.mpr hx, fun _ hi => by simp [bot] at hi⟩
      exact (WellFounded.rank_lt_of_rel ex).le
  · rintro ⟨_, _, r, _, h⟩
    exact (InvImage.wf r wellFounded_lt).mono (fun _ _ he => h _ _ he)

theorem enumeration (t : Seq) : Nonempty (ℕ ≃ Hub (spine t).Point) := by
  let f := fun n => Hub.node ((spine t).root n)
  have hf : Function.Injective f := fun _ _ h => congrArg Sigma.fst (Hub.node.inj h)
  let _ := Infinite.of_injective f hf
  exact Cardinal.eq.mp (mk_nat.trans (mk_eq_aleph0 _).symm)

/-- Replace the negative clause of E with supplied ordinal-valued ranks.
This theorem does not yet arithmetize the verification in set theory. -/
theorem ranked_test (i : Mu) : Test.E i ↔
    ∃ (t : Seq) (x : Kappa → ColumnReal) (e : ℕ ≃ Hub (spine t).Point),
      Presents t i ∧ ∀ δ, ∃ k, Ranked e (pattern t) (Test.lowEdges x δ) k := by
  constructor
  · rintro ⟨t, x, ht, ok⟩
    obtain ⟨e⟩ := enumeration t
    refine ⟨t, x, e, ht, fun δ => ?_⟩
    obtain ⟨k, hk⟩ := ok δ
    exact ⟨k, (no_copy_iff_ranked e).mp hk⟩
  · rintro ⟨t, x, e, ht, ok⟩
    refine ⟨t, x, ht, fun δ => ?_⟩
    obtain ⟨k, hk⟩ := ok δ
    exact ⟨k, (no_copy_iff_ranked e).mpr hk⟩

end Certificate
end Continuum
