import Continuum.CollapseBackground

/-! # Well-founded recursion and collapse for arbitrary Boolean-valued relations -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values.CollapseProof
open Value SmallName SmallName.Internal bSet BooleanTest.Game
open Iteration.Final (Same)
variable {P I : Type} [Preorder P] {p q : P} {R : I → I → Value P}

/-- Refine a total Boolean row to a single choice, by taking the first
enabled label in a ground well-order. -/
theorem refineRow (A : I → Value P) (total : (⨆ i, A i).atCond q) :
    ∃ B : I → Value P, (⨆ i, B i).atCond q ∧
      (∀ i j r, (B i).atCond r → (B j).atCond r → i = j) ∧
      ∀ i r, (B i).atCond r → (A i).atCond r := by
  let B (i : I) := A i ⊓ ⨅ j : {j // WellOrderingRel j i}, (A j.val)ᶜ
  refine ⟨B,?_,?_,fun _ _ h => h.1⟩
  · apply (some_at ..).mpr
    intro r d
    let S := {i | ∃ s ≤ r, (A i).atCond s}
    obtain ⟨s,e,i,v⟩ := (some_at ..).mp total r d
    obtain ⟨j,⟨t,l,h⟩,m⟩ := (IsWellOrder.wf (r := WellOrderingRel)).has_min S ⟨i,s,e,v⟩
    exact ⟨t,l,j,h,(all_at ..).mpr fun k u b w =>
      m k.val ⟨u,b.trans l,w⟩ k.property⟩
  · intro i j r h g
    rcases trichotomous_of WellOrderingRel i j with e|e|e
    · exact ((all_at ..).mp g.2 ⟨i,e⟩ r le_rfl h.1).elim
    · exact e
    · exact ((all_at ..).mp h.2 ⟨j,e⟩ r le_rfl g.1).elim

/-- A name for one index at which the inductive assertion fails locally. -/
structure Row (C : I → P → Prop) (q : P) where
  bit : I → Value P
  total : (⨆ i, bit i).atCond q
  single : ∀ i j r, (bit i).atCond r → (bit j).atCond r → i = j
  bad : ∀ i r, r ≤ q → (bit i).atCond r → ¬ C i r

/-- Boolean induction, deduced directly from the absence of descending
sequence names. The induction predicate need only be local under density. -/
theorem inductionAt (well : FoundedAt p R) (C : I → P → Prop)
    (downward : ∀ i q r, r ≤ q → C i q → C i r)
    (locality : ∀ i q, q ≤ p → dense q (C i) → C i q)
    (step : ∀ i q, q ≤ p → (∀ j r, r ≤ q → (R j i).atCond r → C j r) → C i q) :
    ∀ i s, s ≤ p → C i s := by
  have fail (i : I) (s : P) (e : s ≤ p) (n : ¬ C i s) :
      ∃ q ≤ s, (close (C i))ᶜ.atCond q := by
    by_contra! h
    apply n
    apply locality i s e
    intro r d
    obtain ⟨t,b,u|u⟩ := casesAt (close (C i)) r
    · obtain ⟨v,g,c⟩ := u t le_rfl
      exact ⟨v,g.trans b,c⟩
    · exact (h t (b.trans d) u).elim
  intro i s d
  by_contra n
  obtain ⟨q,b,h⟩ := fail i s d n
  have qp := b.trans d
  let init : Row C q := {
    bit := fun j => Value.const P (j = i)
    total := pick_at i rfl
    single := fun _ _ _ e f => Eq.trans e (Eq.symm f)
    bad := by
      intro j r e a w
      have ji : j = i := a
      subst j
      apply h r e
      intro t l
      exact ⟨t, le_rfl, downward i r t l w⟩ }
  have next (F : Row C q) : ∃ G : Row C q, ∀ i j r, r ≤ q →
      (F.bit i).atCond r → (G.bit j).atCond r → (R j i).atCond r := by
    let A (j : I) := (close (C j))ᶜ ⊓ ⨆ k, F.bit k ⊓ R j k
    have total : (⨆ j, A j).atCond q := by
      apply (some_at ..).mpr
      intro r e
      obtain ⟨t,l,k,a⟩ := (some_at ..).mp F.total r e
      have tbad := F.bad k t (l.trans e) a
      have tp := l.trans (e.trans qp)
      have missing : ¬ (∀ j u, u ≤ t → (R j k).atCond u → C j u) :=
        fun ok => tbad (step k t tp ok)
      push Not at missing
      obtain ⟨j,u,g,m,f⟩ := missing
      obtain ⟨v,o,z⟩ := fail j u (g.trans tp) f
      exact ⟨v,(o.trans g).trans l,j,z,
        pick_at k ⟨Value.down _ (o.trans g) a,Value.down _ o m⟩⟩
    obtain ⟨B,bt,bs,sub⟩ := refineRow A total
    have bad : ∀ j r, r ≤ q → (B j).atCond r → ¬ C j r := by
      intro j r _ v c
      apply (sub j r v).1 r le_rfl
      intro t l
      exact ⟨t,le_rfl,downward j r t l c⟩
    refine ⟨⟨B,bt,bs,bad⟩,?_⟩
    intro i j r _ x y
    apply Value.regular
    intro t l
    obtain ⟨v,g,k,bk,edge⟩ := (some_at ..).mp (sub j r y).2 t l
    have e := F.single k i v bk (Value.down _ (g.trans l) x)
    exact ⟨v,g,e ▸ edge⟩
  choose succ link using next
  let seq (m : ℕ) : Row C q := Nat.rec init (fun _ => succ) m
  apply well q qp (fun m => (seq m).bit) (fun m a b r _ => (seq m).single a b r)
  refine ⟨(all_at ..).mpr fun m => (seq m).total,?_⟩
  refine (all_at ..).mpr fun m => (all_at ..).mpr fun a => (all_at ..).mpr fun j => ?_
  apply (imp_at ..).mpr
  intro r e x
  apply (imp_at ..).mpr
  intro t l y
  exact link (seq m) a j t (l.trans e) (Value.down _ l x) y

end Continuum.FiniteHeight.Values.CollapseProof
end
