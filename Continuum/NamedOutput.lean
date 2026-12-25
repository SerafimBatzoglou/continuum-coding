import Continuum.NamedClauses

/-! # The internal six assertions and all power equalities for the named output -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points mono strict)
open FiniteHeight.Tower (inf regular)
open Iteration.Prescribe (compose)
variable {P R E : Type} [Preorder P] [Preorder R] {m : ℕ}

open Iteration (Plan)
open Iteration.Prescribe (LabelsAt Combined FinitePart)
open Iteration.Final (Output K Address length)
open StationaryName
variable {G : Arithmetic (base 0) (base 1)}
    {U : Stems m 1 P} {X : Cells 1 P} {W : Cells m P}

open scoped Flypitch bSet
open SmallName.Internal Fol Iteration.Final FiniteHeight.Tower.Full
variable {n : ℕ} {T : Stems (n+1) 1 P} {Y : Cells (n+1) P}
    {L : LabelsAt P Addresses}

theorem NamedClauses.force [Nonempty P] (h : NamedClauses n P) : assertions P n = ⊤ := by
  apply top_unique
  intro p _
  rw [assertions_at]
  refine ⟨?_,?_,?_,fun j Y Z d e q _ => h.unique j Y Z d e q,
    fun j Y q _ => h.positive j Y q,?_⟩
  · intro Y
    obtain ⟨x,hx⟩ := h.lower Y
    apply le_cone.mp
    apply le_iSup_of_le x
    apply le_cone.mpr
    apply (all_at ..).mpr
    intro i q _ bad
    exact hx i q (fun k => (reads_iff ..).mp ((all_at ..).mp bad k))
  · intro j
    obtain ⟨Y,d,e⟩ := h.total j
    exact le_cone.mp (le_iSup_of_le Y (le_iSup_of_le d (e.ge.trans' le_top)))
  · intro Y
    obtain ⟨j,d,e⟩ := h.onto Y
    exact le_cone.mp (le_iSup_of_le j (le_iSup_of_le d (e.ge.trans' le_top)))
  · intro j Y q _ g r l a
    exact h.negative j Y q g r l ((stationary_iff Y).mp a)

theorem NamedClauses.enumeration (h : NamedClauses m P) :
    Enumerates P (base (m+1)) (base (m+2)) := by
  choose F d all using h.total
  refine ⟨F,fun Y p => ?_⟩
  obtain ⟨j,b,g⟩ := h.onto Y
  have z := (h.unique j (F j) Y (d j) b p (by rw [all]; trivial) (by rw [g]; trivial)).1
  exact ⟨p,le_rfl,j,z⟩

theorem Bottom.safe [Nonempty P] (rules : Fact3) (z : Layer Y G X T) (l : 2 ≤ n+1)
    (D : Plan (Program z.current L)) : Preserving D.Cond := by
  have h := (z.after (start D) (quotient z.closed D)).1
  exact ⟨inferInstance,h.cards rules,fun a b δ d =>
    Large.preserves a b d (total_size z l D) (Large.finite (a _ d) _)⟩

theorem Bottom.plateau [Nonempty P] {t : TreesAt G T} {D : Plan (Program t L)}
    (pr : Uncollapsed D.Cond) (c : NamedClauses n D.Cond) (j : ℕ) (le : j < n+2) :
    boolean_realize_sentence (_root_.V (Value D.Cond)) (powerEq j (n+2)) = ⊤ := by
  rw [powerEq_by j (n+2) (fun y => current (through_of pr j) (DVec.cons y DVec.nil) 0)
    (fun y => current (through_of pr (n+2))
      (DVec.cons y (DVec.cons (SmallName.ground D.Cond (base j).ord) DVec.nil)) 0)]
  rw [compare_upper (c.enumeration.smaller (FiniteHeight.mono (Nat.le_of_lt_succ le))),
    lower_of_reals (FiniteHeight.Tower.inf j) (real D) (distinct D),inf_top_eq]

end Continuum.Preparation
end
