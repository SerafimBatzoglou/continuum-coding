import Continuum.OrdinalCuts
import Flypitch4.Zfc

/-! # The ordinals of the internally specified hereditary domain -/

noncomputable section
open scoped Flypitch
namespace Continuum.SmallName
open Cardinal Language Value

variable {κ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P]
open scoped bSet
open bSet
variable {p q : P}

namespace Internal
variable {a b : Ordinal.{0}}

theorem small_ord (inf : ℵ₀ ≤ κ) (cap : Collects κ P) (x : Obj P)
    (ord : OrdAt x p) (sz : (x ∈ᴮ domain κ P).atCond p) :
    (x ∈ᴮ ground P (Order.succ κ).ord).atCond p := by
  induction x generalizing p with
  | mk I f v ih =>
    let x : Obj P := .mk I f v
    let a := (Order.succ κ).ord
    have sub (y : Obj P) (q : P) (qp : q ≤ p) (h : (y ∈ᴮ x).atCond q) :
        (y ∈ᴮ ground P a).atCond q := by
      apply (y ∈ᴮ ground P a).regular
      intro r rq
      obtain ⟨s,sr,i,vi,e⟩ := (raw_member ..).mp h r rq
      have sp := sr.trans (rq.trans qp)
      have m := entry_mem x i vi
      have u := domain_transitive inf cap p x (f i) s sp ((x ∈ᴮ domain κ P).down sp sz) m
      have g := ih i (ord_member ord sp m) u
      exact ⟨s,sr,mem_subst (eq_flip e) (eq_refl _ _) g⟩
    apply (mem_ground ..).mpr
    intro q qp
    obtain ⟨r,rq,b,_,e⟩ := cut (a := a) x (p := q)
      (fun y z s sq => ord.1 y z s (sq.trans qp)) (fun y s sq => sub y s (sq.trans qp))
    have ms := mem_subst e (eq_refl _ _) ((x ∈ᴮ domain κ P).down (rq.trans qp) sz)
    exact ⟨r,rq,b,(ground_size inf cap b r).mp ms,e⟩

theorem ord_eq_subst {x y : Obj P} (e : (x =ᴮ y).atCond p) (ord : OrdAt x p) :
    OrdAt y p := by
  have eq := (eq_iff x y p).mp e
  exact ⟨fun u v q qp hu hv => (eq v q qp).mp (ord.1 u v q qp ((eq u q qp).mpr hu) hv),
    fun u q qp hu => ord.2 u q qp ((eq u q qp).mpr hu)⟩

def ordinalValue (x : Obj P) : Value P :=
  transitive x ⊓ ⨅ y : Obj P, y ∈ᴮ x ⟹ transitive y

theorem ordinal_iff (x : Obj P) (p : P) : (ordinalValue x).atCond p ↔ OrdAt x p := by
  simp only [ordinalValue,inf_at,all_at,imp,imp_at,transitive_iff,OrdAt]

theorem succ_eq (inf : ℵ₀ ≤ κ) (cap : Collects κ P) (x : Obj P) :
    ordinalValue x ⊓ small x (ground P κ.ord) = x ∈ᴮ ground P (Order.succ κ).ord := by
  rw [small_eq inf cap]
  apply Value.ext
  intro p
  rw [inf_at,ordinal_iff]
  refine ⟨fun h => small_ord inf cap x h.1 h.2,fun h => ?_⟩
  rw [← ordinal_iff,← inf_at]
  apply Value.regular
  intro q qp
  obtain ⟨r,rq,b,lt,e⟩ := (mem_ground ..).mp h q qp
  exact ⟨r,rq,(ordinal_iff x r).mpr (ord_eq_subst (eq_flip e) (ground_ord b r)),
    mem_subst (eq_flip e) (eq_refl _ _) ((ground_size inf cap b r).mpr lt)⟩

end Internal

end Continuum.SmallName
end
