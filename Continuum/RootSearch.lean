import Continuum.SupportBounds
import Continuum.AdjustmentProduct

/-! # A support root that can be separated from all earlier choices -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value Sealing
variable {θ ρ : Cardinal.{0}} {P R V X Y : Type} [Preorder P] [Preorder R]
    {p q : P} {s : X → Set V} {idx : X → Index ρ} {W : X → P → Prop} {root : Set V}

theorem shorter_limit (lt : θ < ρ) (cl : ShortClosed ρ P)
    {f : Index θ → P} (h : Antitone f) : ∃ q, ∀ i, q ≤ f i := by
  let b := Index.ofOrd _ (ord_strictMono lt)
  have e : Index.rank b = θ.ord := Index.rank_ofOrd _
  let u (j : Iio b) : Index θ := Index.ofOrd _ ((Index.rank_lt_rank.mpr j.property).trans_eq e)
  have mono : Monotone u := by
    intro a c l
    by_contra! d
    have t := Index.rank_lt_rank.mpr d
    simp only [u,Index.rank_ofOrd,Index.rank_lt_rank] at t
    exact l.not_gt t
  obtain ⟨q,d⟩ := cl b (f ∘ u) (h.comp_monotone mono)
  refine ⟨q,fun i => ?_⟩
  let x : Iio b := ⟨Packing.lift lt.le i,Index.rank_lt_rank.mp
    (by rw [Packing.lift_eq,e]; exact Index.rank_lt i)⟩
  have m : u x = i := Index.rank_inj (by simp [u,x])
  exact (show q ≤ f (u x) from d x).trans (m ▸ le_rfl)

structure Barrier (θ ρ : Cardinal.{0}) (V P : Type) (p : P) [Preorder P] where
  cond : P
  le : cond ≤ p
  bound : Index ρ
  used : Set V
  size : #used ≤ θ

def Abundant (idx : X → Index ρ) (W : X → P → Prop) (p : P) :=
  ∀ q ≤ p, ∀ b, ∃ t ≤ q, ∃ x, W x t ∧ b ≤ idx x

theorem root_search (A : Arithmetic θ ρ) (cl : ShortClosed ρ P) (h : Abundant idx W p)
    (small : ∀ x, #(s x) < θ) :
    ∃ q ≤ p, ∃ r : Set V, #r < θ ∧ Room θ s idx W r q := by
  by_contra! no
  let B := Barrier θ ρ V P p
  let old (i : Index θ) (f : Iio i → B) := ⋃ j, (f j).used
  have make (i : Index θ) (f : Iio i → B) :
      ∃ z : B, (Antitone fun j => (f j).cond) →
        (∀ j, z.cond ≤ (f j).cond) ∧
        ∀ r : Delta.Roots θ (old i f), Block s idx W r.val z.used z.bound z.cond := by
    have start : ∃ a ≤ p, (Antitone fun j => (f j).cond) → ∀ j, a ≤ (f j).cond := by
      by_cases b : (Antitone fun j => (f j).cond) ∧ Nonempty (Iio i)
      · obtain ⟨a,l⟩ := Batch.shorter A.lt.le cl i _ b.1
        obtain ⟨j⟩ := b.2
        exact ⟨a,(l j).trans (f j).le,fun _ => l⟩
      · exact ⟨p,le_rfl,fun a j => (b ⟨a,⟨j⟩⟩).elim⟩
    obtain ⟨a,l,m⟩ := start
    have size : #(old i f) ≤ θ := Delta.union_bound A.reg.aleph0_le (Index.small i).le
      (fun j => (f j).size)
    obtain ⟨q,k,b,U,z,g⟩ := bounded_pool (p := a) A cl (A.few V _ size) (fun _ => W)
      Subtype.val (fun r t d => no t (d.trans l) r.val r.property.2)
    exact ⟨⟨q,k.trans l,b,U,z⟩,fun t => ⟨fun j => k.trans (m t j),g⟩⟩
  choose next ok using make
  let F := wellFounded_lt.fix (C := fun _ : Index θ => B)
    (fun i g => next i (fun j => g j.val j.property))
  have eq (i) : F i = next i (fun j => F j.val) := WellFounded.fix_eq _ _ _
  have below (i) : ∀ j < i, (F i).cond ≤ (F j).cond := by
    induction i using WellFounded.induction (wellFounded_lt (α := Index θ)) with
    | h i ih =>
      have dec : Antitone fun j : Iio i => (F j.val).cond := by
        intro a b l
        rcases l.eq_or_lt with rfl|lt
        · exact le_rfl
        · exact ih b.val b.property a.val lt
      intro j l
      rw [eq i]
      exact (ok i (fun t => F t.val) dec).1 ⟨j,l⟩
  have dec : Antitone fun i => (F i).cond := by
    intro i j l
    exact l.eq_or_lt.elim (fun e => e ▸ le_rfl) (below j i)
  obtain ⟨q,d⟩ := shorter_limit A.lt cl dec
  obtain ⟨a⟩ := Index.nonempty A.reg.aleph0_le
  obtain ⟨b,g⟩ := A.high.strict_bound ((mk_ord_toType _).trans_lt A.lt) (fun i => (F i).bound)
  obtain ⟨t,k,x,w,u⟩ := h q ((d a).trans (F a).le) b
  let r := s x ∩ ⋃ j, (F j).used
  have size : #r < θ := (mk_le_mk_of_subset inter_subset_left).trans_lt (small x)
  obtain ⟨i,v⟩ := Delta.bounded_stage A.reg (fun j => (F j).used) size inter_subset_right
  have block : Block s idx W r (F i).used (F i).bound (F i).cond := by
    rw [eq i]
    exact (ok i (fun j => F j.val) (fun _ _ l => dec l)).2 ⟨r,v,size⟩
  exact block t (k.trans (d i)) x w ((g i).le.trans u) inter_subset_left
    (fun y m => ⟨m.1,mem_iUnion.mpr ⟨i,m.2⟩⟩)

end Continuum.Preparation
end
