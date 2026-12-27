import SingularClauses
noncomputable section
open scoped Flypitch bSet
namespace Singular.Recipe
open Continuum SmallName Internal Language Value Cardinal Godel SingularProduct Read BoolSet Write
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p : P}
  {U A c B D : Z} {T : Trees}

theorem smallRange {I : Type} (g : I → Z) (s : #I ≤ K) (h : ∀ i, Inside (g i)) :
    Inside (ZFSet.range g) := by
  have le := ZFSet.lift_card_range_le (f := g)
  simp only [Cardinal.lift_id] at le
  refine ZFSet.hereditarily_iff.mpr ⟨le.trans s, ?_⟩
  intro x hx
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hx
  exact h i

theorem smallPr {x y : Z} (a : Inside x) (b : Inside y) : Inside (pr x y) := by
  rw [pr,← show (Singular.pair ⟨x,a⟩ ⟨y,b⟩).val = _ from pair_val _ _]
  exact (Singular.pair ⟨x,a⟩ ⟨y,b⟩).property

def decision (x : Z) (b : Bool) : Z × Z := if b then ({x},∅) else (∅,{x})
def demand (x : Z) (b : Bool) (y : Z) : Z × Z := if b then ({y},{x}) else ({x,y},∅)

abbrev Which := (Bits × Bool) ⊕ Σ n, Labels n
def present (q : Visible T) : Which → Prop
  | .inl (x,b) => bit T x b q.out
  | .inr ⟨n,i⟩ => i ∈ (q.out.1 n).supp

def clause (q : Visible T) : Which → Z × Z
  | .inl (x,b) => decision (flag x) b
  | .inr ⟨n,i⟩ =>
    let a := (q.out.1 n).val i
    demand (flag i.1.val) i.2 (cell i.1 a.height a.val)

def condition (q : Visible T) := ZFSet.range fun i : {i // present q i} =>
  pr (clause q i.val).1 (clause q i.val).2

theorem whichSize : #Which ≤ K := by
  have inf : ℵ₀ ≤ K := aleph0_le_aleph _
  have bo : #Bool ≤ K := (show #Bool < ℵ₀ from mk_lt_aleph0).le.trans inf
  have la n : #(Labels n) ≤ K := by
    simp only [Labels,mk_prod,Cardinal.lift_id]
    exact (mul_le_mul' (placeSmall n) bo).trans_eq (mul_eq_self inf)
  simp only [Which,mk_sum,mk_sigma,mk_prod,Cardinal.lift_id]
  refine (add_le_add ((mul_le_mul' (mk_ord_toType K).le bo).trans_eq (mul_eq_self inf))
    ?_).trans_eq (Cardinal.add_eq_self inf)
  apply (sum_le_sum _ (fun _ => K) la).trans
  rw [sum_const,Cardinal.lift_id,Cardinal.lift_id,mk_nat]
  exact (mul_le_mul' inf le_rfl).trans_eq (mul_eq_self inf)

theorem conditionSmall (q : Visible T) : Inside (condition q) := by
  have e : Inside ∅ := by rw [height]; exact smallEmpty (aleph0_le_aleph _)
  have one (j : Fields) : Inside {point j} := by
    let a : V := ⟨_,top.property.mem (inTop j)⟩
    simpa [a] using finite_pair a a
  have two (i j : Fields) : Inside {point i,point j} :=
    finite_pair ⟨_,top.property.mem (inTop i)⟩ ⟨_,top.property.mem (inTop j)⟩
  apply smallRange _ ((mk_le_of_injective Subtype.val_injective).trans whichSize)
  rintro ⟨⟨x,b⟩|⟨n,i⟩,_⟩
  · cases b
    · exact smallPr e (one _)
    · exact smallPr (one _) e
  · simp only [clause,demand]
    split
    · exact smallPr (one _) (one _)
    · exact smallPr (two _ _) e

theorem condIff (q : Visible T) : pr B D ∈ condition q ↔
    ∃ i, present q i ∧ clause q i = (B,D) := by
  simp only [condition,ZFSet.mem_range,Subtype.exists,ZFSet.pair_inj,Prod.ext_iff]
  exact exists_congr fun _ => by simp [and_left_comm]

def joined (g : Z → Value P) (B : Z) := ⨆ i : ↥B, g i.val
theorem unfoldFires (a : Obj P) (B D : Z) : fires a B D =
    joined (fun i => name P i ∈ᴮ a) B ⊔ joined (fun i => (name P i ∈ᴮ a)ᶜ) D := rfl
omit [Nonempty P] in
theorem joinEmpty (g : Z → Value P) : joined g ∅ = ⊥ :=
  bot_unique (iSup_le fun i => (ZFSet.notMem_empty _ i.property).elim)
omit [Nonempty P] in
theorem joinOne (g : Z → Value P) (x : Z) : joined g {x} = g x := by
  apply le_antisymm
  · apply iSup_le
    intro i
    rw [ZFSet.mem_singleton.mp i.property]
  exact le_iSup (fun i : ↥({x} : Z) => g i.val) ⟨x,by simp⟩
omit [Nonempty P] in
theorem joinTwo (g : Z → Value P) (x y : Z) :
    joined g {x,y} = g x ⊔ g y := by
  apply le_antisymm
  · apply iSup_le
    intro i
    rcases ZFSet.mem_pair.mp i.property with a | a
    · rw [a]; exact le_sup_left
    · rw [a]; exact le_sup_right
  exact sup_le (le_iSup (fun i : ↥({x,y} : Z) => g i.val) ⟨x,by simp⟩)
    (le_iSup (fun i : ↥({x,y} : Z) => g i.val) ⟨y,by simp⟩)

variable [Nonempty (Visible T)]
def reads (T : Trees) [Nonempty (Visible T)] (d : Z × Z) := fires (record T) d.1 d.2
theorem decisionVal (x : Bits) (b : Bool) :
    reads T (decision (flag x) b) = side (table T) x b := by
  cases b <;> simp only [reads,decision,ite_true,Bool.false_eq_true,ite_false,unfoldFires,
    joinEmpty,joinOne,bot_sup_eq,sup_bot_eq,flag,point,record,write_mem,side]

theorem demandVal {n : ℕ} (i : Places n) (b : Bool) (k y : N n) :
    reads T (demand (flag i.val) b (cell i k y)) =
    (side (table T) i.val b)ᶜ ⊔ Write.node (table T) i k y := by
  cases b <;> simp only [reads,demand,ite_true,Bool.false_eq_true,ite_false,unfoldFires,
    joinEmpty,joinOne,joinTwo,sup_bot_eq,flag,cell,point,record,write_mem,side,Write.node,
    compl_compl]
  exact sup_comm _ _

theorem readCone (p q : Visible T) :
    (∀ i, present q i → (reads T (clause q i)).atCond p) ↔
    (Value.cone q).atCond p := by
  rw [cone_iff]
  constructor
  · intro h
    constructor
    · intro x b m
      have d := h (.inl (x,b)) m
      rw [clause,decisionVal,sideAtTable] at d
      exact d
    intro n i m r l bitR
    have d := h (.inr ⟨n,i⟩) m
    rw [clause,demandVal,imp_at] at d
    have u := d ⟨r⟩ ((showPart T).mono l) ((sideAtTable ..).mpr bitR)
    exact ((nodeAt _ _ bitR (p := ⟨r⟩)).mp u).choose_spec
  · intro h
    have vis : p ≤ q := order_iff.mpr h
    rintro (⟨x,b⟩|⟨n,i⟩) m
    · rw [clause,decisionVal,sideAtTable]
      exact h.1 x b m
    rw [clause,demandVal,imp_at]
    intro r l s
    have t := (sideAtTable ..).mp s
    exact (nodeAt _ _ t).mpr ⟨((q.out.1 n).val i).mem,
      (direct (l.trans vis)).2 n i m _ le_rfl t⟩

theorem conditionVal (u a t : α) (v : α → Obj (Visible T)) (q : Visible T)
    (hu : v u = name _ U) (ha : v a = record T) (ht : v t = name _ (condition q))
    (tr : U.IsTransitive) (m : condition q ∈ U) :
    truth (activeM u a t) v = Value.cone q := by
  apply Value.ext
  intro p
  rw [activeAt _ _ _ _ hu ht tr m,ha,← readCone]
  constructor
  · intro h i e
    exact h _ _ ((condIff q).mpr ⟨i,e,rfl⟩)
  · intro h b d e
    obtain ⟨i,l,k⟩ := (condIff q).mp e
    have j := h i l
    rw [k] at j
    exact j

end Singular.Recipe
end
