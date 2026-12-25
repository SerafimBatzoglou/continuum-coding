module

public import Continuum.Spine
public import Continuum.Cantor

/-!
# A countable pattern which tests isomorphism of presentations

The graph for a fixed u uses only finite strings of bits and natural numbers.
The reverse implication does not assume that t occurs in any list.
-/

@[expose] public section

namespace Continuum

def IsoCode (t u : Seq) : Prop :=
  ∃ e : ℕ ≃ ℕ, ∀ i j, t (Cantor.pair i j) = u (Cantor.pair (e i) (e j))

theorem IsoCode.refl (t : Seq) : IsoCode t t := ⟨Equiv.refl ℕ, fun _ _ => rfl⟩

theorem IsoCode.symm {t u : Seq} (h : IsoCode t u) : IsoCode u t := by
  obtain ⟨e, h⟩ := h
  exact ⟨e.symm, fun i j => by rw [h, e.apply_symm_apply, e.apply_symm_apply]⟩

theorem IsoCode.trans {t u v : Seq} (h : IsoCode t u) (k : IsoCode u v) :
    IsoCode t v := by
  obtain ⟨e, he⟩ := h
  obtain ⟨g, hg⟩ := k
  exact ⟨e.trans g, fun i j => (he i j).trans (hg _ _)⟩

namespace Presentation

abbrev Row := Bool × ℕ × ℕ

/-- Data above the recorded level are padded with a fixed default. -/
@[ext]
structure Node (u : Seq) where
  level : ℕ
  data : ℕ → Row
  pad : ∀ i, level < i → data i = default
  left : ∀ i, i ≤ level → (data i).2.1 ≤ level → (data (data i).2.1).2.2 = i
  right : ∀ i, i ≤ level → (data i).2.2 ≤ level → (data (data i).2.2).2.1 = i
  bits : ∀ i j, i ≤ level → j ≤ level → Cantor.pair i j ≤ level →
    (data (Cantor.pair i j)).1 = u (Cantor.pair (data i).2.1 (data j).2.1)

variable {u t : Seq}

theorem agree {x y : Node u} (h : x.level = y.level)
    (e : ∀ i, i ≤ x.level → x.data i = y.data i) : x = y := by
  apply Node.ext h
  funext i
  by_cases hi : i ≤ x.level
  · exact e i hi
  · rw [x.pad i (by omega), y.pad i (by omega)]

instance (u : Seq) : Countable (Node u) := by
  let encode : Node u → Σ n, Fin (n + 1) → Row :=
    fun x => ⟨x.level, fun i => x.data i⟩
  apply Function.Injective.countable (f := encode)
  intro x y he
  have h : x.level = y.level := congrArg Sigma.fst he
  apply agree h
  intro i hi
  let atIndex : (Σ n, Fin (n+1) → Row) → Row := fun a =>
    if h' : i ≤ a.1 then a.2 ⟨i, Nat.lt_succ_of_le h'⟩ else default
  have he' := congrArg atIndex he
  have hi' : i ≤ y.level := h ▸ hi
  simpa [atIndex, encode, hi, hi'] using he'

def forest (u : Seq) : Forest (Node u) where
  level x := x.level
  bit x := (x.data x.level).1
  child x y := y.level = x.level + 1 ∧ ∀ i, i ≤ x.level → x.data i = y.data i
  next_level _ _ h := h.1
  parent x y z h k := by
    have he : x.level = y.level := Nat.succ.inj (h.1.symm.trans k.1)
    exact agree he (fun i hi => (h.2 i hi).trans (k.2 i (he ▸ hi)).symm)

def truncate (u t : Seq) (e : ℕ ≃ ℕ)
    (h : ∀ i j, t (Cantor.pair i j) = u (Cantor.pair (e i) (e j))) (n : ℕ) : Node u where
  level := n
  data i := if i ≤ n then (t i, e i, e.symm i) else default
  pad i hi := ite_eq_right (Nat.not_le_of_gt hi)
  left i hi hh := by
    simp only [ite_eq_left hi] at hh ⊢
    simp [hh]
  right i hi hh := by
    simp only [ite_eq_left hi] at hh ⊢
    simp [hh]
  bits i j hi hj hij := by simp [hi, hj, hij, h]

theorem path_of_iso (h : IsoCode t u) : (forest u).Path t := by
  obtain ⟨e, he⟩ := h
  refine ⟨truncate u t e he, fun _ => rfl, ?_, ?_⟩
  · intro n
    simp [forest, truncate]
  · intro n
    refine ⟨rfl, ?_⟩
    intro i hi
    change i ≤ n at hi
    simp [truncate, hi, Nat.le_succ_of_le hi]

theorem path_permutation (g : ℕ → Node u)
    (lev : ∀ n, (forest u).level (g n) = n) (bits : ∀ n, (forest u).bit (g n) = t n)
    (ch : ∀ n, (forest u).child (g n) (g (n+1))) :
    ∃ e : Equiv.Perm ℕ, (∀ i, e i = ((g i).data i).2.1) ∧
      ∀ i j, t (Cantor.pair i j) = u (Cantor.pair (e i) (e j)) := by
  change ∀ n, (g n).level = n at lev
  change ∀ n, ((g n).data (g n).level).1 = t n at bits
  let r := fun i => (g i).data i
  have stable (i n : ℕ) (hi : i ≤ n) : (g n).data i = r i := by
    induction n, hi using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      exact ((ch n).2 i (by rw [lev]; exact hn)).symm.trans ih
  let f := fun i => (r i).2.1
  let b := fun i => (r i).2.2
  have left : Function.LeftInverse b f := by
    intro i
    let n := i + f i
    have he := (g n).left i (by rw [lev]; unfold n; omega)
    rw [stable i n (by unfold n; omega), lev] at he
    have eq := he (by change f i ≤ n; unfold n; omega)
    rw [stable (f i) n (by unfold n; omega)] at eq
    exact eq
  have right : Function.RightInverse b f := by
    intro i
    let n := i + b i
    have he := (g n).right i (by rw [lev]; unfold n; omega)
    rw [stable i n (by unfold n; omega), lev] at he
    have eq := he (by change b i ≤ n; unfold n; omega)
    rw [stable (b i) n (by unfold n; omega)] at eq
    exact eq
  refine ⟨⟨f, b, left, right⟩, fun _ => rfl, ?_⟩
  intro i j
  let k := Cantor.pair i j
  let n := i + j + k
  have eq := (g n).bits i j (by rw [lev]; unfold n; omega)
    (by rw [lev]; unfold n; omega) (by rw [lev]; change k ≤ n; unfold n; omega)
  rw [stable k n (by unfold n; omega), stable i n (by unfold n; omega),
    stable j n (by unfold n; omega)] at eq
  have hk := bits k
  rw [lev] at hk
  exact hk.symm.trans eq

theorem iso_of_path (h : (forest u).Path t) : IsoCode t u := by
  obtain ⟨g,lev,bits,ch⟩ := h
  obtain ⟨e,_,a⟩ := path_permutation g lev bits ch
  exact ⟨e,a⟩

abbrev Vertex (u : Seq) := Hub (forest u).Point

instance (V : Type*) [Countable V] : Countable (Hub V) := by
  let f : Hub V → Option (Option V)
    | .c => none
    | .d => some none
    | .node v => some (some v)
  apply Function.Injective.countable (f := f)
  intro x y
  cases x <;> cases y <;> simp [f]

theorem countable_vertex (u : Seq) : Countable (Vertex u) := by infer_instance

def K (u : Seq) : Triples (Vertex u) := Hub.J (forest u).Adj

theorem universal : Copy (pattern t) (K u) ↔ IsoCode t u :=
  ((forest u).copy_iff_path t).trans ⟨iso_of_path, path_of_iso⟩

end Presentation
end Continuum
