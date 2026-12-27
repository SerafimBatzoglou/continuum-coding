import SingularWideEquivalence
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Zone
open Continuum SmallName Internal Language Value Cardinal Godel Ranks
open SingularProduct.Moving (Page Book signed mark signDense)
open BoolSet (name inj name_mem applied groundTest noConst compose compSlot)
open Language.Matrix (add add_none add_some)
open SmallName.Compiled (t_and t_mem t_neg)
variable {κ : Cardinal.{0}} {P : Type} [Preorder P] {α : Type} {p q : P}
    {T : SingularProduct.Moving.Table κ} {Q : Read.Queries} {u : Zone κ}

variable [Nonempty P]
def ordinalSlots (κ : Cardinal.{0}) (P : Type) [Preorder P] [Nonempty P] : SmallName.Coordinates P (I κ) :=
  ⟨name P ∘ pt,fun h => pt_inj (inj h)⟩
def domain (κ : Cardinal.{0}) (P : Type) [Preorder P] [Nonempty P] := family (ordinalSlots κ P).point
def write (A : I κ → Value P) := (ordinalSlots κ P).write A
def trace (κ : Cardinal.{0}) (x : Obj P) := (ordinalSlots κ P).trace x

theorem domainEq (p : P) : (domain κ P =ᴮ name P κ.ord.toZFSet).atCond p := by
  apply (Internal.eq_iff ..).mpr
  intro x q _
  rw [domain,family_mem,name_mem]
  constructor
  · intro h r l
    obtain ⟨u,d,i,e⟩ := h r l
    exact ⟨u,d,_,pt_in i,e⟩
  · intro h r l
    obtain ⟨u,d,x,m,e⟩ := h r l
    obtain ⟨i,rfl⟩ := pt_onto m
    exact ⟨u,d,i,e⟩

theorem write_mem (A : I κ → Value P) (x : I κ) :
    (name P (pt x) ∈ᴮ write A) = A x := congrFun ((ordinalSlots κ P).trace_write A) x

theorem write_at (x : Obj P) (A : I κ → Value P) (p : P) :
    (x ∈ᴮ write A).atCond p ↔
      dense p (fun q => ∃ i, (A i).atCond q ∧ (x =ᴮ name P (pt i)).atCond q) := by
  rw [write,Coordinates.write,bSet.mem,some_at]
  rfl

theorem writeExt {A B : I κ → Value P}
    (h : ∀ q ≤ p, ∀ i, (A i).atCond q ↔ (B i).atCond q) :
    (write A =ᴮ write B).atCond p := by
  apply (Internal.eq_iff ..).mpr
  intro x q l
  rw [write_at,write_at]
  constructor
  · intro m r k
    obtain ⟨u,d,i,a,e⟩ := m r k
    exact ⟨u,d,i,(h u (d.trans (k.trans l)) i).mp a,e⟩
  · intro m r k
    obtain ⟨u,d,i,a,e⟩ := m r k
    exact ⟨u,d,i,(h u (d.trans (k.trans l)) i).mpr a,e⟩

theorem allWrite (a : α) (f : Language.Matrix (Option α)) (v : α → Obj P)
    {A : I κ → Value P} (e : v a = write A) :
    truth (.all a f) v =
      ⨅ i, (A i)ᶜ ⊔ truth f (add v (name P (pt i))) := by
  rw [all_truth,e]
  rfl

theorem exWrite (a : α) (f : Language.Matrix (Option α)) (v : α → Obj P)
    {A : I κ → Value P} (e : v a = write A) :
    truth (Language.Matrix.ex a f) v =
      ⨆ i, A i ⊓ truth f (add v (name P (pt i))) := by
  rw [Language.Matrix.ex,truth,allWrite _ _ _ e,compl_iInf]
  simp only [truth,compl_sup,compl_compl]

theorem allDomain (a : α) (f : Language.Matrix (Option α)) (v : α → Obj P)
    (e : v a = domain κ P) :
    truth (.all a f) v = ⨅ i : I κ, truth f (add v (name P (pt i))) :=
  truth_all_family _ _ _ _ e

def Within (κ : Cardinal.{0}) (x : Obj P) (p : P) :=
  ∀ y : Obj P, ∀ q ≤ p, (y ∈ᴮ x).atCond q → (y ∈ᴮ domain κ P).atCond q

theorem subAt (x k : α) (v : α → Obj P) (e : v k = domain κ P) (p : P) :
    (truth (Language.Matrix.subset x k) v).atCond p ↔ Within κ (v x) p := by
  simp only [Language.Matrix.subset,truth,all_at,_root_.imp,imp_at,Language.Matrix.add_none,
    Language.Matrix.add_some,e,Within]

theorem normalize (x : Obj P) (h : Within κ x p) :
    (x =ᴮ write (trace κ x)).atCond p := by
  apply (Internal.eq_iff ..).mpr
  intro y q l
  rw [write_at]
  constructor
  · intro m r k
    obtain ⟨s,d,i,e⟩ := (family_mem ..).mp (h _ _ l m) r k
    exact ⟨s,d,i,mem_subst e (eq_refl _ _) (Value.down _ (d.trans k) m),e⟩
  · intro m
    apply Value.regular
    intro r k
    obtain ⟨s,d,i,a,e⟩ := m r k
    exact ⟨s,d,mem_subst (eq_flip e) (eq_refl _ _) a⟩

theorem subWrite (A : I κ → Value P) (p : P) : Within κ (write A) p := by
  intro y q _ m
  apply (family_mem ..).mpr
  intro r k
  obtain ⟨s,d,i,_,e⟩ := (write_at ..).mp m r k
  exact ⟨s,d,i,e⟩


end Singular.Wide.Zone
end
