import Continuum.CountableCapture
import Continuum.FurtherKnaster

/-! # Thinning new uncountable sequences using countable covers -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName Limits
open BooleanTest.Game (pick_at left_at right_at)

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

def Frequent (f : Mu → R → Value P) (S : Set R) (p : P) :=
  ∀ q ≤ p, ∀ a : Mu, ∃ r ≤ q, ∃ i ≥ a, ∃ x ∈ S, (f i x).atCond r

theorem Frequent.down (h : Frequent f S p) (l : q ≤ p) : Frequent f S q :=
  fun _ d => h _ (d.trans l)

theorem avoid_many (cl : Captures P) [Countable I] (T : I → Set R)
    (no : ∀ i, ∀ q ≤ p, ¬ Frequent f (T i) q) :
    ∃ q ≤ p, ∃ a : Mu, ∀ i : I, ∀ r ≤ q, ∀ j ≥ a, ∀ x ∈ T i, ¬ (f j x).atCond r := by
  let D (i : I) (a : Mu) (q : P) := ∀ r ≤ q, ∀ j ≥ a, ∀ x ∈ T i, ¬ (f j x).atCond r
  have many (i : I) (q : P) (l : q ≤ p) : ∃ r ≤ q, ∃ a, D i a r := by
    have h := no i q l
    unfold Frequent at h
    push Not at h
    exact h
  obtain ⟨q,l,t,sm,g⟩ := cl I Mu p D many (fun _ _ _ _ k u _ m => u _ (m.trans k))
  let _ := sm.to_subtype
  obtain ⟨b,hb⟩ := regular_mu.strict_bound
    (mk_le_aleph0.trans_lt aleph0_lt_aleph_one) (fun a : t => a.val)
  refine ⟨q,l,b,?_⟩
  intro i r k j m x u e
  obtain ⟨s,d,a,v,z⟩ := g i r k
  exact z s le_rfl j ((hb ⟨a,v⟩).le.trans m) x u (Value.down _ d e)

theorem Frequent.thin (h : Frequent f S p) (cl : Captures P)
    [Countable I] (g : R → I) :
    ∃ q ≤ p, ∃ a : I, Frequent f {x ∈ S | g x = a} q := by
  by_contra! bad
  obtain ⟨q,l,a,t⟩ := avoid_many cl (fun i => {x ∈ S | g x = i})
    (fun i r k => bad r k i)
  obtain ⟨r,k,j,m,x,e,v⟩ := h q l a
  exact t (g x) r k j m x ⟨e,rfl⟩ v

theorem covered_before (cl : Captures P) (a : Mu) (h : (sequence f).atCond p) :
    ∃ q ≤ p, ∃ T : Set R, T.Countable ∧
      ∀ i < a, ∀ r ≤ q, ∀ x, (f i x).atCond r → x ∈ T := by
  have : Countable (Iio a) := mu_initial a
  obtain ⟨q,k,T,sm,hits⟩ := cl (Iio a) R p (fun i x r => (f i.val x).atCond r)
    (fun i r l => (some_at ..).mp ((all_at ..).mp h.1 _) r l)
    (fun _ _ _ _ l => Value.down _ l)
  refine ⟨q,k,T,sm,?_⟩
  intro i lt r l x m
  obtain ⟨s,d,y,u,e⟩ := hits ⟨i,lt⟩ r l
  have eq : x = y := (imp_at ..).mp ((all_at ..).mp ((all_at ..).mp
    ((all_at ..).mp h.2 i) x) y) s (d.trans (l.trans k)) ⟨Value.down _ d m,e⟩
  exact eq.symm ▸ u

theorem fixed_before (cl : ShortClosed ℵ₁ P) (a : Mu) (h : (sequence f).atCond p) :
    ∃ q ≤ p, ∃ x : Iio a → R, ∀ i, (f i.val (x i)).atCond q := by
  let D (i : Iio a) (q : P) := ∃ x, (f i.val x).atCond q
  have many (i q) (l : q ≤ p) : ∃ r ≤ q, D i r :=
    (some_at ..).mp ((all_at ..).mp h.1 _) q l
  obtain ⟨q,k,t⟩ := Preparation.Batch.together regular_mu cl (Index.small a) p D many
    (fun _ _ _ l e => e.imp fun _ => Value.down _ l)
  exact ⟨q,k,Classical.axiomOfChoice t⟩

end Continuum.Iteration.Prescribe
end
