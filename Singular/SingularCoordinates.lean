import SingularGround
noncomputable section
open scoped Flypitch bSet
namespace Singular.BoolSet
open Continuum SmallName Internal Language Value Cardinal Godel SingularProduct
open Language.Matrix (add)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p : P}

theorem digits : Function.Injective digit := by
  intro x y h
  apply Continuum.Index.rank_inj
  simpa only [digit,Ordinal.rank_toZFSet] using congrArg ZFSet.rank h

theorem inK (x : Bits) : digit x ∈ top.val :=
  Ordinal.toZFSet_mem_toZFSet_iff.mpr (Continuum.Index.rank_lt x)
theorem ontoK (x : Z) (m : x ∈ top.val) : ∃ i, digit i = x := by
  obtain ⟨a,l,e⟩ := Ordinal.mem_toZFSet_iff.mp m
  exact ⟨Continuum.Index.ofOrd a l,by rw [digit,Continuum.Index.rank_ofOrd]; exact e⟩

def coords (P : Type) [Preorder P] [Nonempty P] : Coordinates P Bits :=
  ⟨name P ∘ digit,fun h => digits (inj h)⟩
def domain (P : Type) [Preorder P] [Nonempty P] := family (coords P).point
def write (A : Bits → Value P) := (coords P).write A
def trace (x : Obj P) := (coords P).trace x

theorem domainEq (p : P) : (domain P =ᴮ name P top.val).atCond p := by
  apply (Internal.eq_iff ..).mpr
  intro x q _
  rw [domain,family_mem,name_mem]
  constructor
  · intro h r l
    obtain ⟨u,d,i,e⟩ := h r l
    exact ⟨u,d,_,inK i,e⟩
  · intro h r l
    obtain ⟨u,d,x,m,e⟩ := h r l
    obtain ⟨i,rfl⟩ := ontoK x m
    exact ⟨u,d,i,e⟩

theorem write_mem (A : Bits → Value P) (x : Bits) :
    (name P (digit x) ∈ᴮ write A) = A x := congrFun ((coords P).trace_write A) x

theorem write_at (x : Obj P) (A : Bits → Value P) (p : P) :
    (x ∈ᴮ write A).atCond p ↔
      dense p (fun q => ∃ i, (A i).atCond q ∧ (x =ᴮ name P (digit i)).atCond q) := by
  rw [write,Coordinates.write,bSet.mem,some_at]
  rfl

theorem writeExt {A B : Bits → Value P}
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
    {A : Bits → Value P} (e : v a = write A) :
    truth (.all a f) v =
      ⨅ i, (A i)ᶜ ⊔ truth f (add v (name P (digit i))) := by
  rw [all_truth,e]
  rfl

theorem exWrite (a : α) (f : Language.Matrix (Option α)) (v : α → Obj P)
    {A : Bits → Value P} (e : v a = write A) :
    truth (Language.Matrix.ex a f) v =
      ⨆ i, A i ⊓ truth f (add v (name P (digit i))) := by
  rw [Language.Matrix.ex,truth,allWrite _ _ _ e,compl_iInf]
  simp only [truth,compl_sup,compl_compl]

theorem allDomain (a : α) (f : Language.Matrix (Option α)) (v : α → Obj P)
    (e : v a = domain P) :
    truth (.all a f) v = ⨅ i, truth f (add v (name P (digit i))) :=
  truth_all_family _ _ _ _ e

theorem applied (F : Language.Matrix Slot) (m x y z : α) (v : α → Obj P) :
    truth (Read.applyM F m x y z) v = truth F (slots (v m) (v x) (v y) (v z)) := by
  have eq : v ∘ slots m x y z = slots (v m) (v x) (v y) (v z) := by
    funext i
    cases i <;> rfl
  rw [Read.applyM,truth_rename,eq]

theorem groundTest (F : Language.Matrix Slot) (m x y z : Z) :
    truth F (slots (name P m) (name P x) (name P y) (name P z)) =
      Value.const P (Read.run F m x y z) := by
  have eq : name P ∘ slots m x y z = slots (name P m) (name P x) (name P y) (name P z) := by
    funext i
    cases i <;> rfl
  rw [← eq]
  exact Value.ext fun p => bounded _ _ p


def Within (x : Obj P) (p : P) :=
  ∀ y : Obj P, ∀ q ≤ p, (y ∈ᴮ x).atCond q → (y ∈ᴮ domain P).atCond q

theorem subAt (x k : α) (v : α → Obj P) (e : v k = domain P) (p : P) :
    (truth (Language.Matrix.subset x k) v).atCond p ↔ Within (v x) p := by
  simp only [Language.Matrix.subset,truth,all_at,_root_.imp,imp_at,Language.Matrix.add_none,
    Language.Matrix.add_some,e,Within]

theorem normalize (x : Obj P) (h : Within x p) :
    (x =ᴮ write (trace x)).atCond p := by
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

theorem subWrite (A : Bits → Value P) (p : P) : Within (write A) p := by
  intro y q _ m
  apply (family_mem ..).mpr
  intro r k
  obtain ⟨s,d,i,_,e⟩ := (write_at ..).mp m r k
  exact ⟨s,d,i,e⟩

end Singular.BoolSet
end
