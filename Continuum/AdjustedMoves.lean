import Continuum.AdjustedGame

/-! # Joining a collection of name witnesses into a single legal position -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Adjusted.Game
open Cardinal Value SmallName SmallName.Internal BooleanTest
open Preparation.Batch (width height infinite height_le FunctionAt)
open Preparation.Batch.Arrays (Domain edgesAt)
open Preparation.Batch.Arrays.Eval (coloring coloring_at avoids embedding ordinalTest)
open BooleanTest.Eval (active edge injection_at orderName)
open BooleanTest.Game (Positions Replies Play Clear left_at right_at pick_at)

open BooleanTest.Game (gather branch_mem gather_mem gather_packed insert_packed)
variable {P : Type} [Preorder P] [Nonempty P] {p q : P}
    {t : ℕ → Value P} {L : Domain → Domain → Domain → Value P} {c : Domain → Mu → Value P}

variable {I : Type} (r : I → P) (W : I → Obj P)
variable {S T : Obj P}

/-- Existing moves remain legal when the set of available replies grows. -/
theorem legal_mono (sub : ∀ z : Obj P, ∀ q ≤ p, (z ∈ᴮ S).atCond q → (z ∈ᴮ T).atCond q)
    {z : Obj P} (h : (legal t L c S z).atCond p) : (legal t L c T z).atCond p := by
  rw [legal,some_at] at h ⊢
  intro q l
  obtain ⟨u,d,F,a⟩ := h q l
  obtain ⟨w,b,x,e,m⟩ := (some_at ..).mp a u le_rfl
  refine ⟨w,b.trans d,F,le_cone.mp (le_iSup_of_le x (le_cone.mpr ⟨e,?_⟩))⟩
  intro y f
  obtain ⟨v,g,hit|more⟩ := m y f
  · exact ⟨v,g,.inl hit⟩
  obtain ⟨k,j,bad|next⟩ := more v le_rfl
  · exact ⟨k,j.trans g,.inr (left_at bad)⟩
  refine ⟨k,j.trans g,.inr (right_at ?_)⟩
  rw [step,some_at] at next ⊢
  intro m' n
  obtain ⟨s,o,i,active,all⟩ := next m' n
  refine ⟨s,o,i,active,(all_at ..).mpr ?_⟩
  intro a
  have ans := (all_at ..).mp all a
  rw [answer,some_at] at ans ⊢
  intro u' e'
  obtain ⟨w',f',G,g'⟩ := ans u' e'
  obtain ⟨k',j',y',link,rest⟩ := (some_at ..).mp g' w' le_rfl
  have sp := o.trans (n.trans (j.trans (g.trans (f.trans (b.trans (d.trans l))))))
  exact ⟨k',j'.trans f',G,le_cone.mp (le_iSup_of_le y' (le_cone.mpr
    ⟨sub _ _ (j'.trans (f'.trans (e'.trans sp))) link,rest⟩))⟩

theorem attach (F x : Bag P) (size : #I ≤ width 2) (m : ∀ i, Packed (width 2) (W i))
    (h : ∀ i, (moves t L c (W i)).atCond (r i))
    (mv : (move t L c (insert (bSet.pair F.val x.val) (gather r W)) F.val x.val).atCond p) :
    ∃ S : Bag P, (link S.val F.val x.val).atCond p ∧ (moves t L c S.val).atCond p := by
  have inf := infinite 2
  let root := bSet.pair F.val x.val
  let S : Obj P := insert root (gather r W)
  have pack : Packed (width 2) S := insert_packed inf (Packed.pair inf F.property x.property)
    (gather_packed r W inf size m)
  refine ⟨⟨S,pack⟩,?_,?_⟩
  · change (root ∈ᴮ insert root (gather r W)).atCond p
    rw [bSet.mem_insert1]
    exact left_at (eq_refl _ _)
  · apply (all_at ..).mpr
    intro z
    apply (imp_at ..).mpr
    intro q l a
    change (z ∈ᴮ insert root (gather r W)).atCond q at a
    rw [bSet.mem_insert1] at a
    apply Value.regular
    intro s d
    obtain ⟨w,b,e|mem⟩ := a s d
    · exact ⟨w,b,pick_at F (pick_at x ⟨e,Value.down _ (b.trans (d.trans l)) mv⟩)⟩
    · obtain ⟨u,k,i,j,f⟩ := (gather_mem ..).mp mem w le_rfl
      have old := (imp_at ..).mp ((all_at ..).mp (h i) z) u j f
      refine ⟨u,k.trans b,legal_mono ?_ old⟩
      intro y v g t
      change (y ∈ᴮ insert root (gather r W)).atCond v
      rw [bSet.mem_insert1]
      exact right_at (branch_mem r W i (g.trans j) y t)

end Continuum.Adjusted.Game
end
