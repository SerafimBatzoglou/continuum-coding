module

public import Continuum.CohenReals
public import Continuum.Prescriptions
public import Continuum.TreeProduct
public import Continuum.Bookkeeping
public import Continuum.Reading

/-!
# Conditional verification in one universe

The data below are sufficient for the conclusion of §7.3. They are
obligations for the forcing proof. They do not give a construction of
the extension or of the bounded checkers.
-/

@[expose] public section
namespace Continuum.Verification
open Set Cardinal Decoder Language.Assembly

/-- A certificate of a positive bit using any presentation and ground
graph. It does not require the final choice function to reproduce old choices. -/
structure Marked (i : Mu) where
  t : Seq
  represents : Presents t i
  G : Triples Mu
  proper : ProperTriples G
  avoids : ¬ Copy (pattern t) G
  z : Kappa → Mu → Mu
  x : Kappa → ColumnReal
  small : ∀ δ, ∃ color : Kappa → Mu, PrefixColors z δ color
  displays : ∀ a b c, Distinct a b c → ¬ Free G z a b c →
    ∃ h, Test.SplitAt z a b c h ∧ Test.Codes (B (x a) (x b) (x c)) h

theorem Marked.positive {i : Mu} (m : Marked i) : Test.E i := by
  refine ⟨m.t,m.x,m.represents,?_⟩
  intro δ
  obtain ⟨color,hc⟩ := m.small δ
  refine ⟨color,excludes_mono m.proper m.avoids hc ?_⟩
  intro a b c dist agree low
  by_contra nonfree
  obtain ⟨h,split,code⟩ := m.displays a b c dist nonfree
  exact split.2 (agree _ (code.low_iff.mp low))

noncomputable def ofReading {V : Type} {tag : V → Mu} {z : V → Mu → Mu}
    {g : Set (Q (Labels.label tag z))} (good : Q.Reads g)
    (inj : Function.Injective z) (small : ∀ δ, ∃ color : V → Mu, PrefixColors z δ color)
    {i : Mu} (f : Kappa ↪ V) (tagged : ∀ a, tag (f a) = i) : Marked i where
  t := Tags.rep i
  represents := Tags.represents i
  G := Tags.G i
  proper := Tags.properG i
  avoids := Tags.avoid (Tags.represents i)
  z := z ∘ f
  x := Q.atVertex g ∘ f
  small := by
    intro δ
    obtain ⟨c,hc⟩ := small δ
    exact ⟨c ∘ f,fun _ _ eq => hc _ _ eq⟩
  displays := by
    intro a b c hd nonfree
    have dist : Distinct (f a) (f b) (f c) :=
      ⟨f.injective.ne hd.1,f.injective.ne hd.2.1,f.injective.ne hd.2.2⟩
    obtain ⟨ν,early,split,code⟩ := Labels.nonfree_label tag z inj
      (tagged a) (tagged b) (tagged c) dist nonfree
    refine ⟨ν,⟨early,split⟩,?_⟩
    simp only [Function.comp_apply,good.read _ _ _ dist,code]
    exact Labels.real_codes _

/-- A single bound must work for all subsequent colorings. -/
def Blocked (i : Mu) : Prop :=
  ∃ u, Presents u i ∧ ∀ x : Kappa → ColumnReal, ∃ δ, ∀ color : Kappa → Mu,
    MonoCopy (Presentation.K u) (Test.lowEdges x δ) color

theorem Blocked.negative {i : Mu} (bad : Blocked i) : ¬ Test.E i := by
  obtain ⟨u,hu,no⟩ := bad
  rintro ⟨t,x,ht,colors⟩
  obtain ⟨δ,h⟩ := no x
  obtain ⟨color,none⟩ := colors δ
  obtain ⟨f,hf,he⟩ := Presentation.universal.mpr (ht.iso hu)
  obtain ⟨g,hg,mono,hp⟩ := h color
  exact none ⟨g ∘ f,hg.comp hf,fun _ _ => mono _ _,fun _ _ _ e => hp _ _ _ (he _ _ _ e)⟩

theorem exact_bits {S : Set Mu} (yes : ∀ i ∈ S, Marked i)
    (no : ∀ i, i ∉ S → Blocked i) : {i | Test.E i} = S := by
  ext i
  exact ⟨fun h => by_contra fun bad => (no i bad).negative h,fun hi => (yes i hi).positive⟩

/-- This statement makes sense in the final universe. A positive reading
is exhibited there without requiring a particular choice of enumeration. -/
structure Tables where
  P : First
  Q : Second
  U : Decoder.Forest
  tables : ReadsTable P Q
  upper : ∀ j, ReadsTree Q j (U j)

namespace Tables
open Table.Cond

noncomputable def fromUnions {I J : Type} {U : Decoder.Forest}
    (q : I → Table.Cond (upperData U)) (dq : Directed (· ≥ ·) q) (mq : Meets q)
    (p : J → Table.Cond (firstData (unionTable q))) (dp : Directed (· ≥ ·) p) (mp : Meets p) :
    Tables :=
  ⟨_,_,U,first_union p dp mp,upper_union q dq mq⟩

noncomputable def target (A : Tables) := Paired.target Packing.tag (keyOf A.P)

end Tables

/-- Both ingredients of a branch pattern are local to the universe of
evaluation, regardless of how many forcing steps have intervened. -/
structure Chosen {ρ : Cardinal.{0}} (T : LevelTree ρ) where
  nodes : Set T.Node
  compat : ∀ x ∈ nodes, ∀ y ∈ nodes, Compatible x y
  cof : ∀ i, ∃ x ∈ nodes, i ≤ x.height

theorem branch_iff {ρ : Cardinal.{0}} {T : LevelTree ρ} (s : T.Splitting)
    {A : Prop} (yes : A → Chosen T) (no : ¬ A → ChainCondition ρ T.Node) :
    T.HasBranch ↔ A := by
  constructor
  · exact fun b => by_contra fun n => s.no_branch (no n) b
  · intro h
    exact LevelTree.branch_of_cofinal (yes h).nodes (yes h).compat (yes h).cof

/-- Only nonexistence of a branch is required for unused upper trees at
the end. Their chain condition need not survive the last ccc forcing. -/
structure Trees (A : Tables) (r : Lambda → RealCode) where
  T : Family
  upperYes : ∀ j, j ∈ selected T → Chosen (A.U j)
  upperNo : ∀ j, j ∉ selected T → ¬ (A.U j).HasBranch
  split : ∀ b n s, (T b n s).Splitting
  lowerYes : ∀ b n, Chosen (T b n (digit (r b) n))
  lowerNo : ∀ b n s, s ≠ digit (r b) n → CCC (T b n s).Node

def Trees.setup {A : Tables} {r : Lambda → RealCode} (B : Trees A r) :
    Setup (keyOf A.P) r where
  P := A.P
  Q := A.Q
  U := A.U
  T := B.T
  key := encodes_key _
  tables := A.tables
  upper := A.upper
  chosen j := by
    refine ⟨fun h => by_contra fun n => B.upperNo j n h,?_⟩
    intro hj
    let d := B.upperYes j hj
    exact LevelTree.branch_of_cofinal d.nodes d.compat d.cof
  sides b n s := branch_iff (B.split b n s)
    (fun h => h.symm ▸ B.lowerYes b n)
    (fun h => ChainCondition.ccc_iff.mpr (B.lowerNo b n s h))

structure Names (r : Lambda → RealCode) where
  P : Type
  support : P → Set Lambda
  finite : ∀ p, (support p).Finite
  ground : Set (Recipe P)
  nice : ∀ w ∈ ground, w.Countable
  L : Lambda → Lambda → Recipe P
  listed : ∀ b w, w ∈ ground → Bookkeeping.Before support b w → ∃ ζ, L b ζ = w
  g : Set P
  covers : ∀ x : RealCode, ∃ w ∈ ground, Bookkeeping.eval g w = x
  uses : ∀ b ζ, r (Bookkeeping.schedule (b,ζ)) = Bookkeeping.eval g (L b ζ)

theorem Names.onto {r : Lambda → RealCode} (N : Names r) : Function.Surjective r :=
  Bookkeeping.onto N.support N.finite N.ground N.nice N.L N.listed N.g N.covers r N.uses

/-- Conditional endpoint. In particular the hypotheses do not include
a cardinality assumption on the continuum, an exact graph or an exact bit set. -/
theorem holds {J : Type} (t : Tests) (checks : Correct t Packing.tag D)
    (A : Tables) (r : Lambda → RealCode) (B : Trees A r) (N : Names r)
    (yes : ∀ i ∈ A.target, Marked i) (no : ∀ i, i ∉ A.target → Blocked i)
    (c : J → Cohen.AddReals Lambda) (directed : Directed (· ≥ ·) c)
    (separates : Cohen.Separated c) :
    (sentence t).holds Hereditary.mem :=
  B.setup.holds t checks (exact_bits yes no) (Cohen.size c directed separates) N.onto

end Continuum.Verification
