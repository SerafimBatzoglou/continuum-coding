import Continuum.BooleanGood
import Continuum.HereditaryOrder

/-! # The full internal hereditary universe at a successor cardinal -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : ℕ}
    {D : Obj P → Value P} {G : Index m → Obj P → Value P}
    {x y z : Obj P} {i j : Index m}

open Language.Matrix (add)
open Iteration.Final Tower.Full
variable {F : Language.Matrix (Params m)}

variable {φ : Existential FiniteHeight.Entry} {bag b : Obj P}

variable {κ μ : Cardinal.{0}} {ψ : Existential FiniteHeight.Entry}

/-- The injection formula only constrains links with the specified
target. Remove other links before increasing that target. -/
theorem inj_larger {f k k' : Obj P} (h : (inj z k f).atCond p)
    (le : (k ⊆ᴮ k').atCond p) : ∃ g : Obj P, (inj z k' g).atCond p := by
  let R (x y : Obj P) := x ∈ᴮ z ⊓ (y ∈ᴮ k ⊓ bSet.pair x y ∈ᴮ f)
  let g := binary z k R
  have eq (x y : Obj P) (q : P) :
      (bSet.pair x y ∈ᴮ g).atCond q ↔ (R x y).atCond q := by
    refine binary_mem ?_ (fun _ _ _ _ w => ⟨w.1,w.2.1⟩)
    intro u v a b r _ e d w
    exact ⟨mem_subst e (eq_refl _ _) w.1,mem_subst d (eq_refl _ _) w.2.1,
      mem_subst (pair_of_eq e d) (eq_refl _ _) w.2.2⟩
  rw [subset_unfold',all_at] at le
  refine ⟨g,?_⟩
  simp only [inj,total,functional,Internal.distinct,inf_at,all_at,imp,imp_at] at h ⊢
  constructor
  · intro x q l m
    apply (some_at ..).mpr
    intro r d
    obtain ⟨s,e,y,b,u⟩ := (some_at ..).mp (h.1 x q l m) r d
    exact ⟨s,e,y,(imp_at ..).mp (le y) s (e.trans (d.trans l)) b,
      (eq _ _ _).mpr ⟨Value.down _ (e.trans d) m,b,u⟩⟩
  · intro x y i q l _ r d b
    have a := (eq _ _ _).mp b.2.2.1
    exact h.2 x y i r (d.trans l) a.2.1 r le_rfl
      ⟨b.1,b.2.1,a.2.2,((eq _ _ _).mp b.2.2.2).2.2⟩

theorem small_mono (le : κ ≤ μ) : Internal.small x (ground P κ.ord) ≤ Internal.small x (ground P μ.ord) := by
  intro p h
  have sub (q : P) : (ground P κ.ord ⊆ᴮ ground P μ.ord).atCond q := by
    rw [subset_unfold',all_at]
    intro y
    apply (imp_at ..).mpr
    intro r _ m
    apply (mem_ground ..).mpr
    intro t k
    obtain ⟨s,d,o,b,e⟩ := (mem_ground ..).mp m t k
    exact ⟨s,d,o,b.trans_le (ord_le_ord.mpr le),e⟩
  apply (some_at ..).mpr
  intro q l
  obtain ⟨r,d,z,v⟩ := (some_at ..).mp h q l
  obtain ⟨s,k,f,m,t,u⟩ := (some_at ..).mp v r le_rfl
  obtain ⟨g,b⟩ := inj_larger u (sub s)
  exact ⟨s,k.trans d,z,pick_at g ⟨m,t,b⟩⟩

theorem hereditary_eq (cap : Collects (base m) P) (x : Obj P) :
    hereditary (base (m+1)) x = x ∈ᴮ domain (base m) P := by
  rw [← small_eq (aleph0_le_aleph _) cap,hereditary,← FiniteHeight.succ]
  apply le_antisymm
  · exact iSup_le fun _ => iSup_le fun l => small_mono (Order.lt_succ_iff.mp l)
  · exact le_iSup_of_le _ (le_iSup_of_le (Order.lt_succ _) le_rfl)

theorem hereditary_cert (cap : Collects (base m) P) {α : Type} (v : α → Obj P)
    (φ : Existential α) :
    existsIn v φ (hereditary (base (m+1))) = cert (base m) v φ := by
  rw [show hereditary (base (m+1)) = fun x : Obj P => x ∈ᴮ domain (base m) P from
    funext (hereditary_eq cap)]
  exact cert_eq _ (aleph0_le_aleph _) cap _

end Continuum.FiniteHeight.Template.Boolean
end
