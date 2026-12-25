import Continuum.TrackedTop

/-! # Continuing precisely the paths selected by a named tuple -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


namespace Stage
variable {a c d : Stage P θ ρ I} {u : Set I} {τ : Cardinal.{0}}
local notation "G" => ranked P θ ρ I

variable {W : Index θ → Stage P θ ρ I → Lines P θ ρ u → Prop} {t : Index θ}

variable {H : Index θ → Trace a u}

variable {E : Index θ ≃ Tag θ}

variable {D : Index θ → u → Index θ → Value P}

abbrev Tuple (P : Type) [Preorder P] (ρ : Cardinal.{0}) {I : Type} (u : Set I) :=
  u → Path P ρ

def Present (c : Stage P θ ρ I) (Y : Tuple P ρ u) :=
  ∀ b, Through c.first c.height (c.top b.val) (Y b)

def Along (E : Index θ ≃ Tag θ) (D : Index θ → u → Index θ → Value P) (t : Index θ)
    (h : Index ρ) (X : Lines P θ ρ u) (p : P) (Y : Tuple P ρ u) :=
  ∀ b k q, q ≤ p → (D t b k).atCond q → (E k).1 < t ∧ Agree q h (X b (E k)) (Y b)

variable {X : Lines P θ ρ u} {Y Z : Tuple P ρ u}

theorem Along.follow (g : Along E D t c.height X d.first Y)
    (fn : FunctionAt (D t) d.first) (v : Valid c X) (w : Present d Y)
    (s : Resources P θ ρ) (reg : RegularHeight ρ) (sub : u ⊆ c.support) (dc : d ≤ c) :
    ∃ L : Lines P θ ρ u, Valid d L ∧ Fresh t d L ∧
      (∀ b l, l.1 < t → Agree d.first c.height (X b l) (L b l)) ∧
      Along E D t d.height L d.first Y := by
  choose ordinary ok ext using fun b l =>
    ((dc.same b.val (sub b.property) _ le_rfl _).mp ((v b l).down dc.first)).extend
      (d.good _ (dc.supp (sub b.property))) reg s.inf dc.height
  let path (b : u) (l : Tag θ) (k : Index θ) := if E k = l then Y b else ordinary b l
  let L (b : u) (l : Tag θ) : Path P ρ := if l.1 < t then
    fun i => traceBit (D t b) (fun k => path b l k i) else d.top b.val l.2
  have read (b l) (h : l.1 < t) (k q) (y : q ≤ d.first) (m : (D t b k).atCond q) :
      Agree q d.height (L b l) (path b l k) := by
    rw [show L b l = _ from ite_eq_left h]
    exact fun i _ r e => trace_at fn _ (e.trans y) (Value.down _ e m)
  refine ⟨L,?_,fun b k => ite_eq_right (lt_irrefl t),?_,?_⟩
  · intro b l
    by_cases h : l.1 < t
    · apply Through.dense
      intro q y
      obtain ⟨r,e,k,m⟩ := (some_at ..).mp (fn.total b) q y
      have z := read b l h k r (e.trans y) m
      by_cases a : E k = l
      · simp only [path,ite_eq_left a] at z
        exact ⟨r,e,((w b).down (e.trans y)).change z.symm⟩
      simp only [path,ite_eq_right a] at z
      exact ⟨r,e,((ok b l).down (e.trans y)).change z.symm⟩
    rw [show L b l = _ from ite_eq_right h]
    exact .entry _ _ _ _
  · intro b l h
    apply Agree.dense
    intro q y
    obtain ⟨r,e,k,m⟩ := (some_at ..).mp (fn.total b) q y
    have z := (read b l h k r (e.trans y) m).symm.cut dc.height
    by_cases a : E k = l
    · simp only [path,ite_eq_left a] at z
      obtain rfl := a
      exact ⟨r,e,(g b k r (e.trans y) m).2.trans z⟩
    simp only [path,ite_eq_right a] at z
    exact ⟨r,e,((ext b l).down (e.trans y)).trans z⟩
  intro b k q y m
  have h := (g b k q y m).1
  have z := read b _ h k q y m
  simp only [path,ite_true] at z
  exact ⟨h,z⟩



theorem Along.common (g : Along E D t h X p Y) (w : Along E D t h X q Z)
    (l : q ≤ p) (fn : FunctionAt (D t) q) (b : u) : Agree q h (Y b) (Z b) := by
  apply Agree.dense
  intro r d
  obtain ⟨z,k,j,m⟩ := (some_at ..).mp (fn.total b) r d
  exact ⟨z,k,(g b j z ((k.trans d).trans l) m).2.symm.trans (w b j z (k.trans d) m).2⟩

theorem unchanged (v : Valid c X) (t : Index θ) :
    ∃ L : Lines P θ ρ u, Valid c L ∧ Fresh t c L ∧ ∀ b l, l.1 < t → X b l = L b l := by
  let L (b : u) (l : Tag θ) := if l.1 < t then X b l else c.top b.val l.2
  refine ⟨L,?_,fun b k => ite_eq_right (lt_irrefl t),fun b l h => (ite_eq_left h).symm⟩
  intro b l
  by_cases h : l.1 < t
  · rw [show L b l = _ from ite_eq_left h]
    exact v b l
  rw [show L b l = _ from ite_eq_right h]
  exact .entry _ _ _ _

end Stage
end Continuum.Preparation.Batch.Grove
end
