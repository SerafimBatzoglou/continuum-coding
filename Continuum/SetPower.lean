import Continuum.SetForcing
import Continuum.InternalBound

/-! # Cardinal comparisons in the Boolean set model

The upper comparison covers arbitrary members of the internal power set
by reading their membership values. The lower comparison uses distinct
names even below an arbitrary condition.
-/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName
open Cardinal Value bSet Preparation

variable {P : Type} [Preorder P] [Nonempty P] {p : P} {μ κ : Cardinal.{0}}

namespace Coordinates

variable {I : Type} (A : Coordinates P I) {x : Obj P}

theorem reconstruct (f : I → Value P)
    (sub : (x ⊆ᴮ family A.point).atCond p)
    (read : ∀ i, ∀ q ≤ p, (f i).atCond q ↔ (A.point i ∈ᴮ x).atCond q) :
    (x =ᴮ A.write f).atCond p := by
  rw [eq_iff_subset_subset,subset_unfold',subset_unfold',inf_at,all_at,all_at]
  rw [subset_unfold',all_at] at sub
  constructor
  · intro z
    apply (imp_at ..).mpr
    intro q l m
    apply Value.regular
    intro r k
    obtain ⟨s,t,i,e⟩ := (family_mem ..).mp ((imp_at ..).mp (sub z) q l m) r k
    have h := mem_subst e (eq_refl _ _) (Value.down _ (t.trans k) m)
    have v : (A.trace (A.write f) i).atCond s := by
      rw [A.trace_write]
      exact (read i s (t.trans (k.trans l))).mpr h
    exact ⟨s,t,mem_subst (eq_flip e) (eq_refl _ _) v⟩
  · intro z
    apply (imp_at ..).mpr
    intro q l m
    apply Value.regular
    intro r k
    obtain ⟨s,t,i,u,e⟩ := (raw_member ..).mp m r k
    exact ⟨s,t,mem_subst (eq_flip e) (eq_refl _ _)
      ((read i s (t.trans (k.trans l))).mp u)⟩

theorem power (f : I → Value P) (p : P) :
    (A.write f ∈ᴮ bv_powerset (family A.point)).atCond p := by
  rw [← le_cone,mem_powerset_iff,A.contained]
  exact le_top

end Coordinates

namespace Internal

/-- The truth value of the existing closed comparison formula with
the two arguments supplied by the environment. -/
def compare (x y : Obj P) : Value P :=
  ⨆ f : Obj P, total x f y ⊓ functional x f y

theorem compare_upper (h : Enumerates P μ κ) :
    compare (bv_powerset (ground P μ.ord)) (ground P κ.ord) = ⊤ := by
  let A := Coordinates.ord P μ.ord
  obtain ⟨F,all⟩ := h
  let g (i : Index κ) := A.write (F i)
  have member (x : Obj P) (q : P) (m : (x ∈ᴮ bv_powerset (ground P μ.ord)).atCond q) :
      (x ∈ᴮ family g).atCond q := by
    rw [← le_cone,mem_powerset_iff,le_cone,slots] at m
    apply (family_mem ..).mpr
    intro r l
    obtain ⟨s,k,j,e⟩ := all (A.trace x) r
    exact ⟨s,k,j,A.reconstruct (F j) (Value.down _ (k.trans l) m) e⟩
  apply top_unique
  intro p _
  obtain ⟨f,hf⟩ := family_cover g (mk_ord_toType _).le p
  apply le_cone.mp
  apply le_iSup_of_le f
  rw [le_cone,cover_iff]
  exact ⟨fun x q l m => hf.1 x q l (member _ _ m),
    fun x y i q l m u => hf.2 x y i q l (member _ _ m) (member _ _ u)⟩

theorem compare_lower_at {I : Type} (a : I → Obj P) (y : Obj P)
    (b : I → Obj P) (mem : ∀ i p, (b i ∈ᴮ y).atCond p)
    (apart : ∀ i j, ∀ q ≤ p, (b i =ᴮ b j).atCond q → i = j) :
    (compare (family a) y).atCond p := by
  let d (i) := bSet.pair (a i) (b i)
  let f := family d
  apply le_cone.mp
  apply le_iSup_of_le f
  rw [le_cone]
  simp only [total,functional,distinct,inf_at,all_at,imp,imp_at,some_at,and_imp]
  constructor
  · intro x q _ m r l
    obtain ⟨s,k,i,e⟩ := (family_mem ..).mp m r l
    exact ⟨s,k,b i,mem i s,mem_subst (pair_of_eq (eq_flip e) (eq_refl _ _))
      (eq_refl _ _) (family_entry d i s)⟩
  · intro x z u q h _ r hg _ _ v w
    apply Value.regular
    intro s l
    obtain ⟨t,k,i,e⟩ := (family_mem ..).mp v s l
    obtain ⟨o,n,j,g⟩ := (family_mem ..).mp w t (k.trans l)
    obtain ⟨ex,eu⟩ := pair_eq e
    obtain ⟨ez,ev⟩ := pair_eq g
    obtain rfl := apart i j o (n.trans (k.trans (l.trans (hg.trans h)))) (eq_trans (eq_flip (Value.down _ n eu)) ev)
    exact ⟨o,n.trans k,eq_trans (Value.down _ n ex) (eq_flip ez)⟩

theorem compare_lower {I : Type} (a : I → Obj P) (y : Obj P)
    (b : I → Obj P) (mem : ∀ i p, (b i ∈ᴮ y).atCond p)
    (apart : ∀ i j p, (b i =ᴮ b j).atCond p → i = j) :
    compare (family a) y = ⊤ := by
  apply top_unique
  intro p _
  exact compare_lower_at a y b mem (fun i j q _ => apart i j q)

end Internal

namespace Internal

theorem lower_of_reals (inf : ℵ₀ ≤ μ) (F : Index κ → ℕ → Value P)
    (distinct : ∀ i j, i ≠ j → ∀ p : P,
      ∃ q ≤ p, ∃ n, (F i n).atCond q ∧ ((F j n)ᶜ).atCond q) :
    compare (ground P κ.ord) (bv_powerset (ground P μ.ord)) = ⊤ := by
  obtain ⟨e⟩ : Nonempty (ℕ ↪ Index μ) := (le_def _ _).mp
    ((Cardinal.mk_nat.le.trans inf).trans_eq (mk_ord_toType _).symm)
  let A := Coordinates.ord P μ.ord
  let g (i : Index κ) := Function.extend e (F i) (fun _ => ⊥)
  let b (i : Index κ) := A.write (g i)
  have eq (i n) : (A.point (e n) ∈ᴮ b i) = F i n := by
    change A.trace (A.write (g i)) (e n) = _
    rw [A.trace_write]
    exact e.injective.extend_apply _ _ _
  rw [slots,slots]
  apply compare_lower _ _ b (fun i => A.power (g i))
  intro i j p h
  by_contra ne
  obtain ⟨q,l,n,u,v⟩ := distinct _ _ ne p
  rw [← eq i n] at u
  rw [← eq j n] at v
  exact v q le_rfl (mem_subst (eq_refl _ _) (Value.down _ l h) u)

end Internal


end Continuum.SmallName
end
