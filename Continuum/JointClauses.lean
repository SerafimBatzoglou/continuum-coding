import Continuum.JointKey

/-! # All six clauses for the actual order starting before the splitting forcing -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName BooleanTest Preparation LevelTree
open StationaryName Blocks Final

variable {B : Set Mu} {X I J : Type} [LinearOrder I] {L : J → LevelTree ℵ₁}
    {e : ∀ j, Numbered (L j)} {pick : I × Bool ↪ J}
    {D : Plan (groundTrees (WithCohen B X) e pick)}
variable {m n : ℕ}

open FiniteHeight (base Points)
open FiniteHeight.Tower.Eval (asBottom graph)
variable (S : Segment (n+1) 1) {e₀ : ∀ j, Numbered (asBottom S.family j)}
    {D₀ : Plan (JointTrees (requested S.key) e₀)} {W : Entries D₀}

theorem joint_clauses (height : 2 ≤ n+1) (extra : S.Extra height) (club : Jech113a)
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (indep : Independent ℵ₀ (asBottom S.family))
    (split : ∀ j, (asBottom S.family j).Splitting) (w : Writes D₀ W) :
    Clauses n D₀.Cond := by
  let _ := nonempty_of_closed (P := A.SplitOrder (requested S.key)) aleph0_lt_aleph_one.le
    A.shortClosed
  have rel := ground_quotient D₀ indep
  have lev := totalLevels D₀ ch rel
  have exactF := lev.exact ch (compose D₀.initial (toQ _ _))
  have test : ExactAt (requested S.key) D₀.Cond := fun i =>
    (Compiled.test_eq_of_bound lev.cc.collects le_rfl i).symm.trans (exactF _ le_rfl i)
  have cl := all_points (firstProjection D₀) A.shortClosed rel lev.cc
  have eq := FiniteHeight.Tower.Eval.graph_eq_of_upper (FiniteHeight.Values.meetsGround cl)
    (F := S.family) (stable_upper (knaster_total D₀ ch) S height extra)
    (key_for test rfl) S.supply S.correct
  have read := read_block w indep split
  constructor
  · intro Y
    obtain ⟨b,h⟩ := fresh_real D₀ (wide_cc lev.cc (FiniteHeight.mono (show 2 ≤ n+2 by omega))) Y
    exact ⟨genericReal D₀ b,h⟩
  · intro b
    refine ⟨Blocks.full W b,StationaryName.tag (Blocks.full W b),?_⟩
    rw [eq]
    exact top_unique fun p _ => (read ..).mpr
      ⟨fun _ _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  · intro Y
    obtain ⟨b,a⟩ := w.onto Y
    refine ⟨b,StationaryName.tag Y,?_⟩
    rw [eq,← a]
    exact top_unique fun p _ => (read ..).mpr
      ⟨fun _ _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  · intro b Y Z d v p g h
    rw [eq] at g h
    obtain ⟨f,l⟩ := (read ..).mp g
    obtain ⟨u,k⟩ := (read ..).mp h
    exact ⟨fun i q a => (f i q a).trans (u i q a).symm,
      fun q a => (l q a).trans (k q a).symm⟩
  · intro b Y p h
    rw [eq] at h
    obtain ⟨f,t⟩ := (read ..).mp h
    have cc := wide_cc (ν := K (n+1)) lev.cc (FiniteHeight.mono height)
    exact (tag_iff_cc club (regK height) cc Y p).mp
      ((same_tag f p le_rfl).mpr ((t p le_rfl).mp trivial))
  · intro b Y p h q l
    rw [eq] at h
    obtain ⟨f,t⟩ := (read ..).mp h
    exact miss_tag fun hit => (t q l).mpr ((same_tag f q l).mp hit)



open scoped Flypitch bSet
open SmallName.Internal Fol

theorem joint_plateau [Nonempty D₀.Cond] (pr : Uncollapsed D₀.Cond) (c : Clauses n D₀.Cond)
    (j : ℕ) (le : j < n+2) :
    boolean_realize_sentence (_root_.V (Value D₀.Cond)) (powerEq j (n+2)) = ⊤ := by
  rw [powerEq_by j (n+2) (fun y => current (through_of pr j) (DVec.cons y DVec.nil) 0)
    (fun y => current (through_of pr (n+2))
      (DVec.cons y (DVec.cons (ground D₀.Cond (base j).ord) DVec.nil)) 0)]
  rw [compare_upper (c.enumeration.smaller (FiniteHeight.mono (Nat.le_of_lt_succ le))),
    lower_of_reals (FiniteHeight.Tower.inf j) (genericReal D₀) (distinctReals D₀),inf_top_eq]

/-- The input is the preparation *before* the first splitting forcing.
No array, relative chain condition, or preservation of the prepared
branch decisions is supplied as an extra hypothesis. -/
theorem joint_output (rules : Fact3) (club : Jech113a) (height : 2 ≤ n+1)
    (h : Prepared (n+1) 0) :
    let B := requested h.data.key
    let _ := nonempty_of_closed (P := A.SplitOrder B) aleph0_lt_aleph_one.le A.shortClosed
    ∃ e : ∀ j, Numbered (asBottom h.data.family j), ∃ D : Plan (JointTrees B e),
      ∃ W : Entries D, Writes D W ∧ (firstProjection D).QuotientCC ℵ₁ ∧
        PairKnaster (ℵ_ 2) D.Cond ∧ DenseSize (base (n+2)) D.Cond ∧ Preserving D.Cond ∧
        UniformAt B D.Cond ∧ Clauses n D.Cond ∧ FiniteHeight.Tower.Full.assertions D.Cond n = ⊤ ∧
        (∀ j < n+2, boolean_realize_sentence (_root_.V (Value D.Cond)) (powerEq j (n+2)) = ⊤) := by
  let B := requested h.data.key
  let _ := nonempty_of_closed (P := A.SplitOrder B) aleph0_lt_aleph_one.le A.shortClosed
  obtain ⟨ch,pow,_,_,extra,f⟩ := h.bottom height
  have lift : Independent ℵ₀ (asBottom h.data.family) ∧
      (∀ j, (asBottom h.data.family j).Normal) ∧ (∀ j, (asBottom h.data.family j).Splitting) :=
    Segment.cast_bottom FiniteHeight.Tower.Syntax.first_eq f.independent f.normal
      (h.data.split 1 le_rfl h.data.le)
  obtain ⟨indep,norm,split⟩ := lift
  obtain ⟨D,W,w⟩ := choose_blocks (B := B) (numbered indep norm split) height ch pow
  have rel := ground_quotient D indep
  have lev := totalLevels D ch rel
  have card := all_preserved ch rel rules
  have size := joint_size D height ch
  have clauses := joint_clauses h.data height extra club ch indep split w
  refine ⟨_,D,W,w,rel,knaster_total D ch,size,⟨inferInstance,card,?_⟩,
    lev.exact ch (compose D.initial (toQ _ _)),clauses,FiniteHeight.Tower.Full.force clauses,
    joint_plateau h.data card clauses⟩
  exact fun a b δ d => Large.preserves a b d size (Large.finite (a _ d) _)

end Continuum.Iteration.Prescribe
end
