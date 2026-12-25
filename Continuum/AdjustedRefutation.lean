import Continuum.AdjustedMoves

/-! # Completeness of omission certificates with collection at a single width -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Adjusted.Game
open Cardinal Value SmallName SmallName.Internal BooleanTest
open Preparation.Batch (width height infinite height_le FunctionAt)
open Preparation.Batch.Arrays (Domain edgesAt)
open Preparation.Batch.Arrays.Eval (coloring coloring_at avoids embedding ordinalTest)
open BooleanTest.Eval (active edge injection_at orderName)
open BooleanTest.Game (Positions Replies Play Clear left_at right_at pick_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q : P}
    {t : ℕ → Value P} {L : Domain → Domain → Domain → Value P} {c : Domain → Mu → Value P}

attribute [local instance 3000] LinearOrder.toDecidableEq

theorem leaf {s : Pos} (h : (conflict c (position P s) ⊔ failure t L (position P s)).atCond p) :
    refutes t L c s p := by
  let f : Bag P := ⟨_,small_position P s⟩
  let x : Bag P := ⟨_,Packed.ground_packed (infinite 2) 0 (by simp)⟩
  let r : Empty → P := Empty.elim
  let W : Empty → Obj P := Empty.elim
  suffices ∃ S : Bag P, (link S.val (position P s) x.val).atCond p ∧
      (moves t L c S.val).atCond p by
    obtain ⟨z,u,v⟩ := this
    exact ⟨z,x,u,v⟩
  apply attach r W f x (by simp) (fun i => nomatch i) (fun i => nomatch i)
  intro q l
  obtain ⟨u,k,g|g⟩ := h q l
  · exact ⟨u,k,.inl g⟩
  · exact ⟨u,k,.inr (left_at g)⟩

theorem insert_ok (s : Pos) (i : ℕ) (a : Domain) (p : P) :
    (submove (position P s) i a (position P (insert (i,a) s))).atCond p := by
  simp only [submove,position_eq,all_at,imp_at,Value.const]
  intro j b q _ m
  rw [Finset.mem_insert,Prod.mk.injEq] at m
  exact m.elim (fun e => right_at e) (fun e => left_at e)

theorem using_replies {s : Pos} {i : ℕ} (on : (active t i).atCond p)
    (T : Domain → Set P) (hits : ∀ a, ∀ q ∈ T a, refutes t L c (insert (i,a) s) q)
    (size : #(Σ a, ↥(T a)) ≤ width 2)
    (pred : ∀ a q, q ≤ p → ∃ v ∈ T a, Compatible q v) : refutes t L c s p := by
  have inf := infinite 2
  let B := Σ a, ↥(T a)
  let r := fun j : B => j.2.val
  choose W x linked legal using fun j : B => hits j.1 _ j.2.property
  let y : Bag P := ⟨_,Packed.of_family inf (fun j => (x j).val) size (fun j => (x j).property)⟩
  let F : Bag P := ⟨_,small_position P s⟩
  suffices ∃ S : Bag P, (link S.val (position P s) y.val).atCond p ∧
      (moves t L c S.val).atCond p by
    obtain ⟨z,u,v⟩ := this
    exact ⟨z,y,u,v⟩
  apply attach r (fun j => (W j).val) F y size (fun j => (W j).property) legal
  apply right_at
  apply right_at
  refine pick_at i ⟨on,(all_at ..).mpr ?_⟩
  intro a
  apply Value.regular
  intro q l
  obtain ⟨v,m,z,k,b⟩ := pred a q l
  let j : B := ⟨a,v,m⟩
  let G : Bag P := ⟨_,small_position P (insert (i,a) s)⟩
  refine ⟨z,k,pick_at G (pick_at (x j) ⟨?_,family_entry (fun j => (x j).val) j z,insert_ok s i a z⟩)⟩
  unfold Game.link
  rw [bSet.mem_insert1]
  exact right_at (BooleanTest.Game.branch_mem r (fun j => (W j).val) j b _ (Value.down _ b (linked j)))

theorem rules_of_step {D : Pos → P → Prop} (st : Replies D (active t))
    (base : ∀ s p, refutes t L c s p → D s p) : Rules D t L c where
  toReplies := st
  clash s p i j a m n ne := by
    apply base
    apply leaf
    apply left_at
    refine pick_at i (pick_at j (pick_at a (pick_at a ?_)))
    rw [position_eq,position_eq]
    exact ⟨m,n,left_at ⟨ne,rfl⟩⟩
  different s p i j a b v m n on off := by
    apply base
    apply leaf
    apply left_at
    refine pick_at i (pick_at j (pick_at a (pick_at b ?_)))
    rw [position_eq,position_eq]
    exact ⟨m,n,right_at (pick_at v ⟨on,off⟩)⟩
  failure s p i j k a b d m n o on off := by
    apply base
    apply leaf
    apply right_at
    refine pick_at i (pick_at j (pick_at k (pick_at a (pick_at b (pick_at d ?_)))))
    rw [position_eq,position_eq,position_eq]
    exact ⟨m,n,o,on,off⟩

theorem local_rules (cap : CollectsAt (width 2) P) :
    Rules (fun s p => ∃ q ≤ p, refutes t L c s q) t L c := by
  refine rules_of_step ⟨?_⟩ (fun _ p x => ⟨p,le_rfl,x⟩)
  intro s p i h a
  let S (k : Domain) : Set P := {q | refutes t L c (insert (i,k) s) q}
  obtain ⟨r,d,T,sub,sm,pred⟩ := cap.select (infinite 2) ((mk_ord_toType _).le.trans (height_le 2)) S p
  refine ⟨r,d,using_replies (Value.down _ d h) T (fun k _ m => sub k m) sm ?_⟩
  intro k q l
  obtain ⟨u,e,v,j,m⟩ := a k q (l.trans d)
  obtain ⟨w,z,x,y,b⟩ := pred k v (j.trans (e.trans l)) m
  exact ⟨w,z,x,y.trans (j.trans e),b⟩

theorem complete (cap : CollectsAt (width 2) P) (col : FunctionAt c p) (h : (avoids t L c).atCond p) :
    (witness t L c).atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨s,d,v,j,W,x,link,m⟩ := refutations (local_rules cap) col h q l
  let F : Bag P := ⟨_,small_position P ∅⟩
  refine ⟨v,j.trans d,pick_at W ⟨pick_at F (pick_at x ⟨link,?_⟩),m⟩⟩
  change (blank (position P ∅)).atCond v
  simp only [blank,position_eq,all_at]
  exact fun _ _ _ _ => Finset.notMem_empty _

end Continuum.Adjusted.Game
end
