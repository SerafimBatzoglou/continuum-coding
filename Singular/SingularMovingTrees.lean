import SingularMovingRegular
/-! The single-tree input for arbitrary successor widths is the one used
at the odd alephs. The labels now range over the entire width. -/
noncomputable section
namespace SingularProduct.Moving
open Cardinal Ordinal Set Continuum LevelTree Shift
variable {κ a : Cardinal.{0}}

def Published (κ : Cardinal.{0}) := ∀ a : Cardinal.{0}, ℵ₀ ≤ a → a < κ →
  ∃ L : LevelTree (Order.succ (Order.succ a)),
    L.Normal ∧ L.Splitting ∧ ChainComplete (Order.succ a) L ∧ Derived (Order.succ a) L ∧
      ∀ i, #(L.level i) ≤ Order.succ a

abbrev Tag (a : Cardinal.{0}) := Index (Order.succ a) × Bool
abbrev Family (a : Cardinal.{0}) := Tag a → LevelTree (Order.succ (Order.succ a))

structure Correct (T : Family a) : Prop where
  normal : ∀ i, (T i).Normal
  split : ∀ i, (T i).Splitting
  closed : ∀ i, NodeClosed (Order.succ a) (T i)
  independent : Independent (Order.succ a) T
  twin : ∀ i, Twin (Order.succ a) T i

theorem tags (inf : ℵ₀ ≤ a) : #(Tag a) ≤ Order.succ a := by
  have t := inf.trans (Order.le_succ _)
  simp only [Tag,mk_prod,Cardinal.lift_id,Index,mk_ord_toType]
  exact (mul_le_mul' le_rfl (mk_lt_aleph0.le.trans t)).trans_eq (mul_eq_self t)

theorem shortPow (h : Arithmetic κ) (inf : ℵ₀ ≤ a) (l : a < κ)
    (ν : Cardinal.{0}) (lt : ν < Order.succ a) :
    (Order.succ a) ^ ν ≤ Order.succ a := by
  apply (power_le_power_left (aleph0_pos.trans_le (inf.trans (Order.le_succ _))).ne'
    (Order.lt_succ_iff.mp lt)).trans
  rw [← h _ inf l.le,← Cardinal.power_mul,mul_eq_self inf]

theorem makeFamily (h : Arithmetic κ) (src : Published κ) (inf : ℵ₀ ≤ a) (l : a < κ) :
    ∃ T : Family a, Correct T := by
  obtain ⟨L,norm,sp,cl,d,thin⟩ := src a inf l
  have u := inf.trans (Order.le_succ _)
  have reg : RegularHeight (Order.succ (Order.succ a)) :=
    ⟨isRegular_succ u,u.trans_lt (Order.lt_succ _)⟩
  have free : Free (Order.succ a) L := fromDerived reg (Order.le_succ _) norm d
  obtain ⟨j,large⟩ := broad (Order.lt_succ _) norm sp
  obtain ⟨e⟩ := (le_def _ _).mp ((tags inf).trans large)
  let r (i : Tag a) : L.Node := ⟨(e i).val,j,(e i).property⟩
  have sep (i k : Tag a) (ne : i ≠ k) : Incompatible (r i) (r k) := by
    intro co
    exact ne (e.injective (Subtype.ext (congrArg Node.val (Node.same co rfl))))
  let c (i : Tag a) : Cut (r i) := ⟨Classical.choice (Shift.iso reg _)⟩
  have all : AllCones (Order.succ a) L := by
    intro A sz f distinct
    exact spread reg u rfl (shortPow h inf l) norm free thin sz f distinct
  exact ⟨family c norm,fun i => (c i).normal _,fun i => (c i).split _ sp,
    fun i => (c i).complete _ (directedComplete cl),
    independent c norm sep all,twins c norm u sep all⟩

abbrev Table (κ : Cardinal.{0}) := ∀ a : Cardinal.{0}, ℵ₀ ≤ a → a < κ → Family a
def Sound (T : Table κ) := ∀ a i k, Correct (T a i k)
theorem table (h : Arithmetic κ) (src : Published κ) : ∃ T : Table κ, Sound T := by
  choose T c using fun a i k => makeFamily h src (a := a) i k
  exact ⟨T,c⟩

variable (S : Scale κ) (T : Table κ)
abbrev rows (n : ℕ) : Tag (S.prev n) → LevelTree (S.height n) := T (S.prev n) (S.inf n) (S.lt n)
theorem forest (g : Sound T) : Forest S (rows S T) :=
  ⟨fun n => tags (S.inf n),fun n => (g _ (S.inf n) (S.lt n)).split,
   fun n => (g _ (S.inf n) (S.lt n)).closed,
   fun n => (g _ (S.inf n) (S.lt n)).independent,
   fun n => (g _ (S.inf n) (S.lt n)).twin⟩

end SingularProduct.Moving
end
