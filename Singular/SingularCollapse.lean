import SingularHull
noncomputable section
namespace SingularHull
open Cardinal Continuum Continuum.Language
variable {κ : Cardinal.{0}} {α : Type} {A x y : Z}

def collapse (A : Z) : Z → Z :=
  ZFSet.mem_wf.fix (C := fun _ : Z => Z) fun x recfn =>
    ZFSet.range fun i : Height.Idx (x ∩ A) =>
      recfn (Height.enum _ i).val (ZFSet.mem_inter.mp (Height.enum _ i).property).1

theorem equation (A x : Z) : collapse A x =
    ZFSet.range (fun i : Height.Idx (x ∩ A) => collapse A (Height.enum _ i).val) := by
  exact WellFounded.fix_eq _ _ _

theorem member : y ∈ collapse A x ↔ ∃ t ∈ x, t ∈ A ∧ collapse A t = y := by
  rw [equation,ZFSet.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    have h := ZFSet.mem_inter.mp (Height.enum (x ∩ A) i).property
    exact ⟨_,h.1,h.2,rfl⟩
  · rintro ⟨t,ht,h,rfl⟩
    obtain ⟨i,e⟩ := (Height.enum (x ∩ A)).surjective ⟨t,ZFSet.mem_inter.mpr ⟨ht,h⟩⟩
    exact ⟨i,congrArg (fun z => collapse A z.val) e⟩

theorem small (inf : ℵ₀ ≤ κ) (sz : A.card ≤ κ) (x : Z) :
    Height.At (Order.succ κ) (collapse A x) := by
  rw [Height.at_succ inf]
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    refine ZFSet.hereditarily_iff.mpr ⟨?_,?_⟩
    · rw [equation]
      have h := ZFSet.lift_card_range_le (f := fun i : Height.Idx (x ∩ A) =>
        collapse A (Height.enum _ i).val)
      simp only [Cardinal.lift_id] at h
      have sub : x ∩ A ⊆ A := fun _ ht => (ZFSet.mem_inter.mp ht).2
      exact h.trans ((ZFSet.card_mono sub).trans sz)
    · intro y hy
      obtain ⟨t,ht,_,rfl⟩ := member.mp hy
      exact ih t ht

theorem fixes {s : Z} (tr : s.IsTransitive) (sub : s ⊆ A) (hx : x ∈ s) :
    collapse A x = x := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    apply ZFSet.ext
    intro z
    rw [member]
    constructor
    · rintro ⟨t,ht,_,rfl⟩
      rwa [ih _ ht (tr x hx ht)]
    · intro hz
      exact ⟨z,hz,sub (tr x hx hz),ih z hz (tr x hx hz)⟩

theorem inj (e : Extensional A) (hx : x ∈ A) (hy : y ∈ A)
    (eq : collapse A x = collapse A y) : x = y := by
  induction x using ZFSet.inductionOn generalizing y with
  | _ x ih =>
    apply e x hx y hy
    intro z hz
    constructor
    · intro zx
      have h : collapse A z ∈ collapse A x := member.mpr ⟨z,zx,hz,rfl⟩
      rw [eq] at h
      obtain ⟨t,ty,ht,f⟩ := member.mp h
      rwa [ih z zx hz ht f.symm]
    · intro zy
      have h : collapse A z ∈ collapse A y := member.mpr ⟨z,zy,hz,rfl⟩
      rw [← eq] at h
      obtain ⟨t,tx,ht,f⟩ := member.mp h
      rwa [← ih t tx ht hz f]

theorem mem_iff (e : Extensional A) (hx : x ∈ A) :
    collapse A x ∈ collapse A y ↔ x ∈ y := by
  rw [member]
  constructor
  · rintro ⟨z,zy,hz,eq⟩
    rwa [← inj e hz hx eq]
  · exact fun h => ⟨x,h,hx,rfl⟩

theorem reflect {S : ℕ → Z} (inc : ∀ n, S n ⊆ S (n+1))
    (m : ∀ x, x ∈ A ↔ ∃ n, x ∈ S n) (e : Extensional A)
    (p : Matrix α) [inst : Fintype α] (v : α → Z)
    (add : ∀ n, extra (S n) p ⊆ S (n+1)) (inA : ∀ i, v i ∈ A) :
    p.eval belongs (collapse A ∘ v) ↔ p.eval belongs v := by
  revert inst
  induction p with
  | mem i j => intro _; simp only [Matrix.eval_mem]; exact mem_iff e (inA i)
  | eq i j =>
    intro _
    rw [Matrix.eval_eq,Matrix.eval_eq]
    exact ⟨inj e (inA i) (inA j),congrArg (collapse A)⟩
  | neg p ih =>
    intro t
    rw [Matrix.eval_neg,Matrix.eval_neg]
    exact not_congr (ih v add inA)
  | and p q ih jh =>
    intro t
    rw [Matrix.eval_and,Matrix.eval_and]
    exact and_congr (ih v (fun n _ h => add n (ZFSet.mem_union.mpr (Or.inl h))) inA)
      (jh v (fun n _ h => add n (ZFSet.mem_union.mpr (Or.inr h))) inA)
  | all a p ih =>
    intro t
    rw [Matrix.eval_all,Matrix.eval_all]
    have sub (n) : extra (S n) p ⊆ S (n+1) :=
      fun _ h => add n (ZFSet.mem_union.mpr (Or.inr h))
    have aux (z : Z) (hz : z ∈ A) :
        p.eval belongs (Matrix.add (collapse A ∘ v) (collapse A z)) ↔
        p.eval belongs (Matrix.add v z) := by
      have eq : Matrix.add (collapse A ∘ v) (collapse A z) = collapse A ∘ Matrix.add v z := by
        funext i
        cases i <;> rfl
      rw [eq]
      apply ih _ sub
      rintro (_|i)
      · exact hz
      · exact inA i
    constructor
    · intro all z hz
      by_contra bad
      obtain ⟨n,hn⟩ := fit inc m v inA
      obtain ⟨w,hw,h₁,h₂⟩ := hasChoice (miss a p) v hn ⟨z,hz,bad⟩
      have wA := (m w).mpr ⟨n+1,add n (ZFSet.mem_union.mpr (Or.inl hw))⟩
      exact h₂ ((aux w wA).mp (all _ ((mem_iff e wA).mpr h₁)))
    · intro all z hz
      obtain ⟨w,hw,wA,rfl⟩ := member.mp hz
      exact (aux w wA).mpr (all w hw)
end SingularHull
