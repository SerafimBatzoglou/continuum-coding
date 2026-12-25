import Continuum.RootProduct
import Continuum.TableRows

/-! # Small supports with enough information on the common root to amalgamate -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value Sealing
variable {θ ρ : Cardinal.{0}} {P R V X Y : Type} [Preorder P] [Preorder R]
    {p q : P} {s : X → Set V} {idx : X → Index ρ} {W : X → P → Prop} {root : Set V}

structure TraceRule (θ : Cardinal.{0}) (π : Projection R P) (V : Type) where
  supp : R → Set V
  small : ∀ r, #(supp r) < θ
  trace : ∀ a : Set V, #a < θ → R → Index θ
  join : ∀ a ha x y, supp x ∩ supp y ⊆ a → trace a ha x = trace a ha y → π.JoinOver x y

def number {Y : Type} (small : #Y ≤ θ) : Y ↪ Index θ :=
  ((le_def _ _).mp (small.trans_eq (mk_ord_toType _).symm)).some

def table_rule {d : Table.Address θ → Value P} {β : Cardinal.{0}} (t : Arithmetic β θ) :
    TraceRule θ (Table.Step.prior d) (Table.Address θ) := by
  let C := (univ : Set (Table.Cell θ))
  have c := t.high
  have few := roots_of_pow c.unct.le (fun κ l =>
    (power_le_power_left (aleph0_pos.trans c.unct).ne' (t.small l)).trans_eq t.power)
  have cs := few _ C (by rw [show C = Set.univ from rfl,mk_univ]; exact Table.Cond.bound_cells c)
  let R (a : Set (Table.Address θ)) := a ×ˢ (univ : Set (Index θ))
  have rs (a : Set (Table.Address θ)) (ha : #a < θ) : #(Delta.Roots θ (R a)) ≤ θ := by
    apply few
    unfold R
    rw [mk_congr (Equiv.Set.prod _ _),mk_prod,lift_id,lift_id,mk_univ,mk_ord_toType]
    exact (mul_le_mul' ha.le le_rfl).trans_eq (mul_eq_self c.unct.le)
  let T (a : Set (Table.Address θ)) :=
    Index θ × Delta.Roots θ C × Delta.Roots θ (R a)
  have sz (a : Set (Table.Address θ)) (ha : #a < θ) : #(T a) ≤ θ := by
    simp only [T,mk_prod,lift_id,mk_ord_toType]
    exact (mul_le_mul' le_rfl ((mul_le_mul' cs (rs _ ha)).trans_eq
      (mul_eq_self c.unct.le))).trans_eq (mul_eq_self c.unct.le)
  let f (a : Set (Table.Address θ)) (ha : #a < θ) (r : Table.Step d) : T a :=
    (r.tab.height,⟨r.tab.ink,subset_univ _,r.tab.small⟩,
      ⟨Table.Cond.trace a r.tab,fun _ hx => ⟨hx.1,mem_univ _⟩,Table.Cond.trace_small c ha _⟩)
  refine ⟨fun r => r.tab.support,fun r => r.tab.few,fun a ha r => number (sz a ha) (f a ha r),?_⟩
  intro a ha x y sub e
  have eq := (number (sz a ha)).injective e
  refine Table.Step.aligned c (congrArg Prod.fst eq) (congrArg (fun t => t.2.1.val) eq) ?_
  intro b hb
  have tr : Table.Cond.trace a x.tab = Table.Cond.trace a y.tab :=
    congrArg (fun t => t.2.2.val) eq
  ext k
  simpa [Table.Cond.trace,sub hb] using Set.ext_iff.mp tr (b,k)



def tree_rule {β : Cardinal.{0}} (t : Arithmetic β θ) (I : Type) (P : Type) [Preorder P] :
    TraceRule θ (Projection.left P (J t I)) I := by
  have count (r : Set I) (hr : #r < θ) : #(↥r → Approx β θ) ≤ θ := by
    rw [mk_arrow,lift_id,lift_id]
    exact (power_le_power_right t.approximations).trans
      ((power_le_power_left (aleph0_pos.trans t.high.unct).ne' (t.small hr)).trans_eq t.power)
  refine ⟨fun x => x.2.supp,fun x => x.2.small,
    fun a ha x => number (count a ha) (fun j => x.2.val j.val),?_⟩
  intro a ha x y sub e p l k
  have eq := (number (count a ha)).injective e
  obtain ⟨q,hq,out⟩ := J.replace y.2 x.2.small (fun j : x.2.supp => x.2.val j.val)
  refine ⟨(p,q),⟨l,?_⟩,⟨k,?_⟩,le_rfl⟩
  · change q ≤ x.2
    intro i
    by_cases h : i ∈ x.2.supp
    · exact (hq ⟨i,h⟩).le
    · rw [J.outside h]
      exact t.root_le _
  · change q ≤ y.2
    intro i
    by_cases h : i ∈ x.2.supp
    · by_cases m : i ∈ y.2.supp
      · exact ((hq ⟨i,h⟩).trans (congrFun eq ⟨i,sub ⟨h,m⟩⟩)).le
      · rw [J.outside m]
        exact t.root_le _
    · exact (out i h).le

def combinedSupport (a : Set V) (b : Set Y) : Set (V ⊕ Y) :=
  Sum.inl '' a ∪ Sum.inr '' b

theorem support_small (inf : ℵ₀ ≤ θ) {a : Set V} {b : Set Y} (u : #a < θ) (v : #b < θ) :
    #(combinedSupport a b) < θ :=
  (mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt inf
    (mk_image_le.trans_lt u) (mk_image_le.trans_lt v))

theorem left_small {r : Set (V ⊕ Y)} (size : #r < θ) : #(Sum.inl ⁻¹' r : Set V) < θ :=
  (mk_le_of_injective (f := fun a : (Sum.inl ⁻¹' r : Set V) =>
    (⟨Sum.inl a.val,a.property⟩ : r)) fun _ _ e =>
      Subtype.ext (Sum.inl.inj (congrArg Subtype.val e))).trans_lt size

theorem right_small {r : Set (V ⊕ Y)} (size : #r < θ) : #(Sum.inr ⁻¹' r : Set Y) < θ :=
  (mk_le_of_injective (f := fun a : (Sum.inr ⁻¹' r : Set Y) =>
    (⟨Sum.inr a.val,a.property⟩ : r)) fun _ _ e =>
      Subtype.ext (Sum.inr.inj (congrArg Subtype.val e))).trans_lt size

def TraceRule.compose {S : Type} [Preorder S] {π : Projection R P} {σ : Projection S R}
    (t : TraceRule θ π V) (u : TraceRule θ σ Y) (inf : ℵ₀ ≤ θ)
    (τ : Projection S P) (eq : ∀ x, τ.proj x = π.proj (σ.proj x)) :
    TraceRule θ τ (V ⊕ Y) := by
  have size : #(Index θ × Index θ) ≤ θ := by
    rw [mk_prod,lift_id,mk_ord_toType,mul_eq_self inf]
  refine ⟨fun x => combinedSupport (t.supp (σ.proj x)) (u.supp x),
    fun x => support_small inf (t.small _) (u.small _),
    fun a ha x => number size (t.trace _ (left_small ha) (σ.proj x),
      u.trace _ (right_small ha) x),?_⟩
  intro a ha x y sub e p px py
  obtain ⟨l,k⟩ := Prod.mk.inj ((number size).injective e)
  rw [eq] at px py
  obtain ⟨r,rx,ry,rp⟩ := t.join _ (left_small ha) _ _ (fun i h =>
    sub ⟨Or.inl (mem_image_of_mem _ h.1),Or.inl (mem_image_of_mem _ h.2)⟩) l p px py
  obtain ⟨z,zx,zy,zr⟩ := u.join _ (right_small ha) _ _ (fun i h =>
    sub ⟨Or.inr (mem_image_of_mem _ h.1),Or.inr (mem_image_of_mem _ h.2)⟩) k r rx ry
  exact ⟨z,zx,zy,(eq z).le.trans ((π.mono zr).trans rp)⟩

end Continuum.Preparation
end
