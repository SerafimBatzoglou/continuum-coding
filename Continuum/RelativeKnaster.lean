import Continuum.GreedyNames

/-! # Knaster for every finite label order from countable covers -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName Limits
open BooleanTest.Game (pick_at left_at right_at)

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

variable {L : Set V → RealCode} {g : Mu → Q L → Value P}

def pool (n : ℕ) (U : Set V) := {x : Q L | x.supp.ncard = n ∧ U ⊆ x.supp}

theorem root_exists (cl : Captures P) (freq : Frequent g univ p) :
    ∃ q ≤ p, ∃ n, ∃ U : Set V, U.Finite ∧ Frequent g (pool n U) q ∧
      ∀ v ∉ U, ∀ r ≤ q, ¬ Frequent g (pool n (insert v U)) r := by
  obtain ⟨q,l,n,a⟩ := freq.thin cl (fun x => x.supp.ncard)
  suffices aux : ∀ k : ℕ, ∀ U : Set V, U.Finite → n ≤ U.ncard + k →
      ∀ t ≤ p, Frequent g (pool n U) t →
      ∃ r ≤ p, ∃ W : Set V, W.Finite ∧ Frequent g (pool n W) r ∧
        ∀ v ∉ W, ∀ b ≤ r, ¬ Frequent g (pool n (insert v W)) b by
    have e : Frequent g (pool n ∅) q := by
      intro r d i
      obtain ⟨w,b,j,u,x,m,o⟩ := a r d i
      exact ⟨w,b,j,u,x,⟨m.2,empty_subset _⟩,o⟩
    obtain ⟨r,b,W,d⟩ := aux n ∅ finite_empty (by simp) q l e
    exact ⟨r,b,n,W,d⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro U fin size t l F
    by_cases no : ∀ v ∉ U, ∀ r ≤ t, ¬ Frequent g (pool n (insert v U)) r
    · exact ⟨t,l,U,fin,F,no⟩
    push Not at no
    obtain ⟨v,hv,r,e,G⟩ := no
    obtain ⟨_,_,_,_,x,⟨hx,sub⟩,_⟩ := G r le_rfl Labels.zero
    have j := ncard_le_ncard sub x.finite
    rw [ncard_insert_of_notMem hv fin,hx] at j
    exact ih (k-1) (by omega) (insert v U) (fin.insert v)
      (by rw [ncard_insert_of_notMem hv fin]; omega) r (e.trans l) G

theorem escaping_pool (cl : Captures P) (freq : Frequent g univ p) :
    ∃ q ≤ p, ∃ T, Frequent g T q ∧ Escapes g T q := by
  obtain ⟨q,l,n,U,fin,F,no⟩ := root_exists cl freq
  let _ := fin.to_subtype
  obtain ⟨r,d,z,G⟩ := F.thin cl (Q.trace U)
  let T := {x ∈ pool (L := L) n U | Q.trace U x = z}
  refine ⟨r,d.trans l,T,G,?_⟩
  intro a s u f sm
  let _ := sm.to_subtype
  let D := (⋃ j : f, j.val.supp) \ U
  have count : D.Countable := (countable_iUnion fun j => j.val.finite.countable).mono
    sdiff_subset
  let _ := count.to_subtype
  obtain ⟨w,b,c,k⟩ := avoid_many cl (p := s) (f := g) (fun v : D => pool n (insert v.val U))
    (fun v t y => no _ v.property.2 _ (y.trans (u.trans d)))
  obtain ⟨o,y,i,m,x,v,e⟩ := G w (b.trans u) (max a c)
  refine ⟨o,y.trans b,i,(le_max_left _ _).trans m,x,v,e,fun j jf hj => ?_⟩
  apply Q.compatible_over_root (Q.trace_eq hj.1.2 v.1.2 (hj.2.trans v.2.symm))
  intro t ht
  by_contra bad
  let t' : D := ⟨t,mem_iUnion.mpr ⟨⟨j,jf⟩,ht.2⟩,bad⟩
  exact k t' o y i ((le_max_right _ _).trans m) x
    ⟨v.1.1,insert_subset ht.1 v.1.2⟩ e

theorem captured_linked (cl : Captures P) (h : (Limits.sequence g).atCond p) :
    ∃ q ≤ p, ∃ t, (linked g t).atCond q := by
  have freq : Frequent g univ p := by
    intro q l a
    obtain ⟨r,k,x,m⟩ := (some_at ..).mp ((all_at ..).mp h.1 a) q l
    exact ⟨r,k,a,le_rfl,x,mem_univ _,m⟩
  obtain ⟨q,l,T,_,e⟩ := escaping_pool cl freq
  exact ⟨q,l,greedy g T,greedy_linked cl (Value.down _ l h) e⟩

theorem relative_linked (cl : ShortClosed ℵ₁ P) (h : (Limits.sequence g).atCond p) :
    ∃ q ≤ p, ∃ t, (linked g t).atCond q :=
  captured_linked (captures_closed cl) h

theorem captured_cc (cl : Captures P) (L : Set V → RealCode) : PreservesCC ℵ₁ P (Q L) := by
  intro p X conflict
  by_contra! bad
  have freq : Frequent X univ p := by
    intro q l a
    obtain ⟨r,k,i,x,v,w⟩ := bad q l a
    exact ⟨r,k,i,w,x,mem_univ _,v⟩
  obtain ⟨q,l,T,G,e⟩ := escaping_pool cl freq
  obtain ⟨r,k,i,_,x,d,u⟩ := G q le_rfl Labels.zero
  let _ := regular_mu.no_max
  obtain ⟨a,b⟩ := exists_gt i
  obtain ⟨s,t,j,ij,y,_,v,c⟩ := e a r k {x} (countable_singleton _)
  exact conflict s (t.trans (k.trans l)) j i (b.trans_le ij).ne' y x v
    (Value.down _ t u) (c x rfl d)

end Continuum.Iteration.Prescribe
end
