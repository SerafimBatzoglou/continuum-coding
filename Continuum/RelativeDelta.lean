import Continuum.UniformSplits

/-! # The common bound precedes the entire coloring decision in the composite order -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

open BooleanTest Test
variable {B : Set Mu} {z w : V → Mu → Mu}

open Preparation Exclusion
variable {X Y : Type} [Preorder R] {π : Projection R P}
variable {L : LabelsAt P V}

theorem many_above (cc : ChainCondition (ℵ_ 2) P) (big : ℵ₁ < #I)
    (d : I → P) (le : ∀ i, d i ≤ p) :
    ∃ q ≤ p, ∀ r ≤ q, ℵ₁ < #{i | Compatible r (d i)} := by
  classical
  let good (r : P) := {i | Compatible r (d i)}
  by_contra! no
  obtain ⟨t,sub,anti,pred⟩ := antichain {r | #(good r) ≤ ℵ₁}
  have hit (i : I) : ∃ x : t, i ∈ good x.val := by
    obtain ⟨r,l,h⟩ := no _ (le i)
    obtain ⟨x,u,w,a,b⟩ := pred r h
    exact ⟨⟨x,u⟩,w,b,a.trans l⟩
  choose a ha using hit
  let f (i : I) : Σ x : t, ↥(good x.val) := ⟨a i,i,ha i⟩
  have inj : Function.Injective f :=
    fun i j h => congrArg (fun x : Σ x : t, ↥(good x.val) => x.2.val) h
  apply big.not_ge
  refine (mk_le_of_injective inj).trans ?_
  rw [mk_sigma]
  have bound := Order.lt_succ_iff.mp ((cc.thin anti).trans_eq Size.succ_one.symm)
  exact (sum_le_mk_mul_iSup _).trans
    ((mul_le_mul' bound (ciSup_le' fun x => sub x.property)).trans_eq
      (mul_eq_self aleph0_lt_aleph_one.le))

abbrev StageLevel (B : Set Mu) (X Y : Type) := Whole (splitLabels (tag B)) X Y

structure LocalLevels (B : Set Mu) (X Y R : Type) [Preorder R] where
  π : Projection R (A.SplitOrder B)
  cc : ChainCondition (ℵ_ 2) R
  rel : π.QuotientCC ℵ₁
  levels : EventualMaps (StageLevel B X Y) R
  realize : ∀ γ (q : StageLevel B X Y) (r : R), q.1.1.first ≤ π.proj r →
    ∃ s, (levels.read γ (cone q)).atCond s
  fixes : ∀ γ a, levels.read γ (pull (Whole.head _ _ _) (cone a)) = pull π (cone a)

variable (E : LocalLevels B X Y R)

/-- The bound is uniform on all triples whose corresponding petal positions
are forced free. The family of decisions remains large after any refinement. -/
theorem LocalLevels.delta (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (x : Kappa → Real R) (p : A.SplitOrder B) :
    ∃ (J : Type) (f : J ↪ Kappa) (c : Chart J (A.VertexSet B))
      (q : J → A.SplitOrder B) (β : Mu), Labels.zero < β ∧
      (∀ i j l, tag B (c.list i l) = tag B (c.list j l)) ∧
      (∃ u ≤ p, ∀ v ≤ u, ℵ₁ < #{i | Compatible v (q i)}) ∧
      ∀ (a : Fin 3 ↪ J) (r : A.SplitOrder B), (∀ i, r ≤ q (a i)) →
        (∀ w, r.Matches (Function.uncurry w) → c.Good (tag B) w a) →
        ∀ s, E.π.proj s ≤ r →
          (edges x β (f (a 0)) (f (a 1)) (f (a 2))).atCond s := by
  have large : ℵ₁ < #Kappa := by
    rw [show #Kappa = ℵ_ 2 from mk_ord_toType _,← Size.succ_one]
    exact Order.lt_succ _
  choose d le height read using fun i =>
    describe A.shortClosed E.rel E.levels E.fixes (x i) p
  obtain ⟨J,f,γ,big,same⟩ := Levels.thin large height
  choose n sm q l ok using fun i => read (f i) γ (same i).le
  obtain ⟨K,g,z,bk,inj,matchZ⟩ := commonRows ch (Size.vertices B) big q
  obtain ⟨U,b,c,u,δ,bu,align,eq⟩ :=
    Numbering.thin ch bk (n ∘ g) (fun i => sm _) (tag B) z inj
  choose r k _ agree using fun i =>
    fixRows (matchZ (b i)) (countable_range (c.q.single i)) δ
  obtain ⟨label,freeze⟩ := freeze_labels align (Size.vertices B)
  obtain ⟨β,pos,bound⟩ := local_bound c u label (splitLabels (tag B)) E.π
  let t := (b.trans g).trans f
  refine ⟨U,t,c.q,r,β,pos,fun i j l => align.tags i j (.inr l),
    many_above (cc_of_knaster regular_kappa.unct.le (A.pairKnaster ch)) bu r
      (fun i => (k i).trans ((l _).trans (le _))),?_⟩
  intro a v lower good
  have h := freeze a v (fun w m => ⟨fun i => agree _ w (m.weaken (lower i)),good w m⟩)
  refine bound v a h (E.levels.read γ) (E.fixes γ) (fun i => x (t (a i))) ?_
  intro i m j
  rw [eq (a i)]
  exact (ok (g (b (a i))) m j).down ((lower i).trans (k _))

end Continuum.Iteration.Prescribe
end
