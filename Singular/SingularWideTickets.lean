import SingularWideCone
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Tickets
open Continuum SmallName Internal Language Value Cardinal Godel
open SingularProduct.Moving (Tag Scale Wiring Columns Stage Book signed select Sep)
open Recipe (decision demand fires activeM activeAt unfoldFires joinEmpty joinOne joinTwo)
variable {κ : Cardinal.{0}} {S : Scale κ} {T : SingularProduct.Moving.Table κ}
    {R : Type} [Preorder R] {w : Wiring κ R (Columns κ)}
    {α : Type} {U B D : Z}

abbrev Small (κ : Cardinal.{0}) := Height.At (Order.succ κ)
theorem smallRange {J : Type} (inf : ℵ₀ ≤ κ) (f : J → Z) (sz : #J ≤ κ)
    (h : ∀ i, Small κ (f i)) : Small κ (ZFSet.range f) := by
  have c := ZFSet.lift_card_range_le (f := f)
  simp only [Cardinal.lift_id] at c
  apply (Height.at_succ inf _).mpr
  refine ZFSet.hereditarily_iff.mpr ⟨c.trans sz,?_⟩
  intro x m
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp m
  exact (Height.at_succ inf _).mp (h i)
theorem smallTwo (inf : ℵ₀ ≤ κ) (x : Small κ B) (y : Small κ D) : Small κ {B,D} := by
  let f : Bool → Z := fun t => if t then B else D
  have e : ZFSet.range f = {B,D} := by
    ext u
    simp [ZFSet.mem_range,f,or_comm,eq_comm]
  rw [← e]
  exact smallRange inf f (mk_lt_aleph0.le.trans inf) (by rintro (_|_) <;> assumption)

theorem smallPr (inf : ℵ₀ ≤ κ) (x : Small κ B) (y : Small κ D) :
    Small κ (pr B D) := smallTwo inf (by simpa using smallTwo inf x x) (smallTwo inf x y)

theorem zone (S : Scale κ) : Zone κ := ⟨S.singular,(S.wide 0).trans (S.wideLt 0)⟩
abbrev Which (S : Scale κ) := Unit ⊕ (Columns κ × Bool) ⊕ Σ n, Tag (S.prev n)

def present (q : Stage S T w) : Which S → Prop
  | .inl _ => True
  | .inr (.inl (x,b)) => q.out.2.2.val x = some b
  | .inr (.inr ⟨n,i⟩) => i ∈ (q.out.1 n).supp

def clause (q : Stage S T w) : Which S → Z × Z
  | .inl _ => decision ((zone S).address (.flag (w (.inl q.out.2.1)))) true
  | .inr (.inl (x,b)) => decision ((zone S).address (.flag (w (.inr x)))) b
  | .inr (.inr ⟨n,i⟩) =>
    let a := (q.out.1 n).val i
    let j := S.page n i.1
    demand ((zone S).address (.flag (j.key S.singular))) i.2
      ((zone S).address (.cell j a.height a.val))

def condition (q : Stage S T w) := ZFSet.range fun i : {i // present q i} =>
  pr (clause q i.val).1 (clause q i.val).2

theorem whichSize (S : Scale κ) : #(Which S) ≤ κ := by
  have inf := S.infκ
  have tag (n : ℕ) : #(Tag (S.prev n)) ≤ κ :=
    (SingularProduct.Moving.tags (S.inf n)).trans (S.wideLt n).le
  have b : #Bool ≤ κ := mk_lt_aleph0.le.trans inf
  simp only [Which,mk_sum,mk_sigma,mk_prod,Cardinal.lift_id]
  apply (add_le_add (mk_le_aleph0.trans inf) _).trans_eq (Cardinal.add_eq_self inf)
  refine (add_le_add ((mul_le_mul' (SingularProduct.Moving.columnSize inf) b).trans_eq
    (mul_eq_self inf)) ?_).trans_eq (Cardinal.add_eq_self inf)
  apply (sum_le_sum _ (fun _ => κ) tag).trans
  rw [sum_const,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_nat]
  exact (mul_le_mul' inf le_rfl).trans_eq (mul_eq_self inf)

theorem conditionSmall (q : Stage S T w) : Small κ (condition q) := by
  have inf := S.infκ
  have d (f : Field κ) : Small κ ((zone S).address f) :=
    Height.down (smallOrd inf (ZFSet.isOrdinal_toZFSet _)
      ((Ordinal.card_toZFSet _).trans (card_ord κ)).le) ((zone S).inside f)
  have one (j : Field κ) : Small κ {(zone S).address j} := by
    simpa using smallTwo inf (d j) (d j)
  have e := smallEmpty inf
  apply smallRange inf _ ((mk_le_of_injective Subtype.val_injective).trans (whichSize S))
  rintro ⟨_|(⟨x,b⟩|⟨n,i⟩),_⟩
  · exact smallPr inf (one _) e
  · cases b
    · exact smallPr inf e (one _)
    · exact smallPr inf (one _) e
  simp only [clause,demand]
  split
  · exact smallPr inf (one _) (one _)
  · exact smallPr inf (smallTwo inf (d _) (d _)) e

theorem condIff (q : Stage S T w) : pr B D ∈ condition q ↔
    ∃ i, present q i ∧ clause q i = (B,D) := by
  simp only [condition,ZFSet.mem_range,Subtype.exists,ZFSet.pair_inj,Prod.ext_iff]
  exact exists_congr fun _ => by simp [and_left_comm]

end Singular.Wide.Tickets
end
