import OmegaAD.Resolved

/-! Extend the condition at a mixed stage with the original names
for its promises. Only a countable segment has to be decided. -/
noncomputable section
namespace OmegaAD.CS.Sheet
open Continuum Value OmegaAD.Tree OmegaAD.Spec Set
variable {P : Type} [Preorder P] {p q : P} {d : I} {R : Rel P} {A : Ground} {x : Sheet P}

def Grows (y x : Sheet P) := x.ht ≤ y.ht ∧ (∀ a ≤ x.ht, y.pay a = x.pay a) ∧ y.book = x.book

theorem extend (m : x.Ready R p) (k : x.ht ≤ d) (h : nat 0 < d) (t : Fixed R d p A)
    (u : ∀ Γ : x.book, Resolved Γ.val d p) :
    ∃ y : Sheet P, y.Grows x ∧ y.ht = d ∧ y.Ready R p := by
  let B (Γ : x.book) := ((u Γ).fragment t (m.good _ Γ.property)
    ((m.early _ Γ.property).trans k)).extend h
  have agree (Γ : x.book) (a : I) (l : a ≤ d) :
      (B Γ).family a = ((u Γ).cell a).val :=
    Fragment.agree _ h l
  let _ := x.few.to_subtype
  let c : Cond A := {
    ht := x.ht
    pay := x.pay
    off := x.off
    strict := fun l e => m.strict _ le_rfl _ _ _ _ l ((t.agrees (l.trans k)).mp e)
    book := range B
    count := countable_range _
    early := by
      rintro _ ⟨Γ,rfl⟩
      exact m.early _ Γ.property
    honors := by
      rintro _ ⟨Γ,rfl⟩ H v
      rw [agree Γ _ k] at v
      exact m.honors p le_rfl _ Γ.property _ ((u Γ).correct _ k) H v }
  obtain ⟨w,e,z,b⟩ := raise c k
  let y : Sheet P := ⟨w.ht,w.pay,w.off,x.book,x.few⟩
  refine ⟨y,⟨e.ht,e.same,rfl⟩,z,?_,m.good,fun _ j => (m.early _ j).trans e.ht,?_⟩
  · intro q l a i b j g f
    exact w.strict g (t.back (g.trans_eq z) l f)
  · intro q l Γ j v r H a
    let S : x.book := ⟨Γ,j⟩
    have member : B S ∈ w.book := by rw [b]; exact mem_range_self _
    apply w.honors _ member H
    rw [agree S _ z.le,← (u S).value z.le l r]
    exact a

theorem boost (joint : Quiet P) (normal : (Rel.normal R).atCond p) (m : x.Ready R p)
    (U : Ground) (a : I) : ∃ r ≤ p, ∃ y : Sheet P, y.Grows x ∧ a ≤ y.ht ∧ y.Ready R r := by
  let d := inc (max x.ht a)
  have g := inc_higher (max x.ht a)
  have h : nat 0 < d := (Pattern.zero_le _).trans_lt g
  obtain ⟨q,l,⟨u⟩⟩ := x.resolve joint d p
  obtain ⟨r,k,c⟩ := decide_bits joint R d q
  obtain ⟨A,t⟩ := fixed c (Value.down _ (k.trans l) normal) U h
  let v (Γ : x.book) : Resolved Γ.val d r :=
    ⟨(u Γ).cell,fun i z => Value.down _ k ((u Γ).correct i z)⟩
  obtain ⟨y,e,z,b⟩ := extend (m.down (k.trans l)) ((le_max_left ..).trans g.le) h t v
  exact ⟨r,k.trans l,y,e,((le_max_right ..).trans g.le).trans_eq z.symm,b⟩

def empty (P : Type) [Preorder P] : Sheet P :=
  ⟨nat 0,fun _ _ => 0,fun _ _ _ => rfl,∅,countable_empty⟩

theorem empty_good (normal : (Rel.normal R).atCond p) : (empty P).Ready R p := by
  refine ⟨?_,fun _ m => m.elim,fun _ m => m.elim,fun _ _ _ m => m.elim⟩
  intro q k a i b j l e
  have h : (Rel.typed R).atCond q := Value.down _ k normal.1
  simp only [Rel.typed,all_at,imp_at] at h
  exact ((Pattern.zero_le _).not_gt ((h a i b j q le_rfl e).1.trans_le l)).elim

end OmegaAD.CS.Sheet
