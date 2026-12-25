import Continuum.OmissionGame

/-! # Gluing local refutations into one small set -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.BooleanTest.Game
open Cardinal Value SmallName SmallName.Internal Eval

variable {P : Type} [Preorder P] [Nonempty P] {p q : P}
    {t : ℕ → Value P} {L : Kappa → Kappa → Kappa → Value P} {c : Kappa → Mu → Value P}

variable {I : Type} (r : I → P) (W : I → Obj P)

/-- The members of W i count only below r i. The cones for different
answers need not be disjoint. -/
def gather : Obj P :=
  bSet.mk (Σ i, (W i).type) (fun j => (W j.1).func j.2)
    (fun j => cone (r j.1) ⊓ (W j.1).bval j.2)

theorem gather_mem (z : Obj P) :
    (z ∈ᴮ gather r W).atCond p ↔
      dense p fun q => ∃ i, q ≤ r i ∧ (z ∈ᴮ W i).atCond q := by
  rw [raw_member]
  constructor
  · intro h q l
    obtain ⟨s,d,⟨i,j⟩,⟨b,m⟩,e⟩ := h q l
    obtain ⟨u,k,a⟩ := b s le_rfl
    exact ⟨u,k.trans d,i,a,Value.down _ k (mem_subst (eq_flip e)
      (eq_refl _ _) (entry_mem (W i) j m))⟩
  · intro h q l
    obtain ⟨s,d,i,b,m⟩ := h q l
    obtain ⟨u,k,j,a,e⟩ := (raw_member ..).mp m s le_rfl
    exact ⟨u,k.trans d,⟨i,j⟩,⟨fun v g => ⟨v,le_rfl,g.trans (k.trans b)⟩,a⟩,e⟩

theorem branch_mem (i : I) (l : p ≤ r i) (z : Obj P)
    (h : (z ∈ᴮ W i).atCond p) : (z ∈ᴮ gather r W).atCond p :=
  (gather_mem ..).mpr fun q d => ⟨q,le_rfl,i,d.trans l,Value.down _ d h⟩

theorem gather_packed {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ)
    (s : #I ≤ κ) (m : ∀ i, Packed κ (W i)) :
    Packed κ (gather r W) := by
  unfold Packed at m
  choose J sz g cl top eq using m
  let B := Σ i, J i
  have size : #B ≤ κ := by
    rw [mk_sigma]
    exact (sum_le_mk_mul_iSup _).trans ((mul_le_mul' s (ciSup_le' sz)).trans_eq (mul_eq_self inf))
  let f : Option B → Obj P := fun z => Option.elim z (gather r W) (fun j => g j.1 j.2)
  refine ⟨Option B,?_,f,?_,none,rfl⟩
  · rw [mk_option]
    exact (add_le_add size (one_le_aleph0.trans inf)).trans_eq (add_eq_self inf)
  · rintro (_|⟨i,k⟩) j
    · change (Σ i, (W i).type) at j
      obtain ⟨i,j⟩ := j
      have all (x : Obj P) (e : g i (top i) = x) (k : x.type) :
          ∃ b, g i b = x.func k := by
        subst x
        exact cl i _ k
      obtain ⟨b,h⟩ := all _ (eq i) j
      exact ⟨some ⟨i,b⟩,h⟩
    · obtain ⟨b,h⟩ := cl i k j
      exact ⟨some ⟨i,b⟩,h⟩

theorem insert_packed {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ)
    {x y : Obj P} (a : Packed κ x) (b : Packed κ y) : Packed κ (insert x y) := by
  obtain ⟨I,s,g,cl,i,rfl⟩ := a
  obtain ⟨J,t,h,ch,j,rfl⟩ := b
  let f : Option (I ⊕ J) → Obj P :=
    fun z => z.elim (insert (g i) (h j)) (Sum.elim g h)
  refine ⟨_,?_,f,?_,none,rfl⟩
  · rw [mk_option,mk_sum,Cardinal.lift_id,Cardinal.lift_id]
    exact (add_le_add ((add_le_add s t).trans_eq (add_eq_self inf)) (one_le_aleph0.trans inf)).trans_eq
      (add_eq_self inf)
  · rintro (_|(_|_)) k
    · revert k
      change ∀ k : (bSet.insert1 (g i) (h j)).type, ∃ z, f z =
        (bSet.insert1 (g i) (h j)).func k
      rw [bSet.insert1_unfold]
      rintro (_|l)
      · exact ⟨some (.inl i),rfl⟩
      · obtain ⟨b,e⟩ := ch j l
        exact ⟨some (.inr b),e⟩
    · obtain ⟨b,e⟩ := cl _ k
      exact ⟨some (.inl b),e⟩
    · obtain ⟨b,e⟩ := ch _ k
      exact ⟨some (.inr b),e⟩

variable {S T : Obj P}

section
omit [Nonempty P]
theorem left_at {u v : Value P} (h : u.atCond p) : (u ⊔ v).atCond p :=
  fun q l => ⟨q,le_rfl,.inl (Value.down _ l h)⟩

theorem right_at {u v : Value P} (h : v.atCond p) : (u ⊔ v).atCond p :=
  fun q l => ⟨q,le_rfl,.inr (Value.down _ l h)⟩

theorem pick_at {ι : Sort*} {f : ι → Value P} (i : ι) (h : (f i).atCond p) :
    (⨆ j, f j).atCond p := le_cone.mp (le_iSup_of_le i (le_cone.mpr h))


end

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

theorem attach (F x : Bag P) (size : #I ≤ ℵ_ 2) (m : ∀ i, Packed (ℵ_ 2) (W i))
    (h : ∀ i, (moves t L c (W i)).atCond (r i))
    (mv : (move t L c (insert (bSet.pair F.val x.val) (gather r W)) F.val x.val).atCond p) :
    ∃ S : Bag P, (link S.val F.val x.val).atCond p ∧ (moves t L c S.val).atCond p := by
  have inf := aleph0_le_aleph (2 : Ordinal.{0})
  let root := bSet.pair F.val x.val
  let S : Obj P := insert root (gather r W)
  have pack : Packed (ℵ_ 2) S := insert_packed inf (Packed.pair inf F.property x.property)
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

end Continuum.BooleanTest.Game
end
