import SingularFirstOnto
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.First
open Continuum Language Cardinal Godel
open Language.Matrix (add add_none add_some)
open Param (Slots Test key ask give phi)
variable {κ : Cardinal.{0}} {α : Type}

open SmallName Internal Value
open FiniteHeight.Template.Boolean (inj inj_subst inj_witness lists list_truth)
open SingularProduct.Moving (Relative)
open SingularProduct.Moving.Bound (onto)
variable {P Q : Type} [Preorder P] [Preorder Q] {μ : Cardinal.{0}}
    {p : P} {β γ : Ordinal.{0}}

open SingularProduct.Moving (Scale Stage Columns Wiring Result)
variable [Nonempty P] {x y : Obj P}
def boundedValue (x : Obj P) :=
  ⨆ w : Obj P, truth (bounded false true) (Param.pair x w)

def limitValue (x : Obj P) :=
  ordinalValue x ⊓ ((bSet.omega ∈ᴮ x) ⊓ (boundedValue x)ᶜ)

def firstValue (x : Obj P) :=
  limitValue x ⊓ (⨅ y : Obj P, (y ∈ᴮ x)ᶜ ⊔ (limitValue y)ᶜ)

def High (P : Type) [Preorder P] (κ : Cardinal.{0}) :=
  ∀ β < κ.ord, ∃ μ < κ, β < μ.ord ∧ SingularProduct.RegularIn μ P

theorem high {R : Type} [Preorder R] {S : Scale κ} {T : SingularProduct.Moving.Table κ}
    {w : Wiring κ R (Columns κ)} (h : Result S T w) (sm : #R ≤ S.width 0) :
    High (Stage S T w) κ := by
  intro β l
  obtain ⟨n,u⟩ := S.reaches _ (lt_ord.mp l)
  refine ⟨_,S.wideLt (n+1),lt_ord.mpr (u.trans (S.increasing (Nat.lt_succ_self n))),
    h.regular _ ⟨S.reg _,S.wide _⟩ (sm.trans_lt (S.increasing (Nat.zero_lt_succ n)))⟩

theorem omegaEq (p : P) : (bSet.omega =ᴮ ground P Ordinal.omega0).atCond p := by
  rw [← ord_aleph0]
  exact omega_is_ground p

theorem above (h : High P κ) (big : ℵ₀ < κ) (p : P) :
    (limitValue (ground P κ.ord)).atCond p := by
  have lt : Ordinal.omega0 < κ.ord := by rw [← ord_aleph0]; exact ord_lt_ord.mpr big
  refine ⟨(Internal.ordinal_iff ..).mpr (ground_ord _ _),
    mem_subst (eq_flip (omegaEq _)) (eq_refl _ _) (mem_lt lt _),?_⟩
  intro q _ b
  obtain ⟨t,_,w,g⟩ := (some_at ..).mp b q le_rfl
  rw [bounded,truth_exists] at g
  obtain ⟨r,_,x,m,v⟩ := (some_at ..).mp g t le_rfl
  obtain ⟨u,d,β,l,e⟩ := (mem_ground ..).mp m r le_rfl
  obtain ⟨μ,z,k,a⟩ := h β l
  have ls : (lists (ground P κ.ord) x w).atCond r := by
    change (truth (Language.Matrix.listOf (some false) none (some true))
      (add (Param.pair (ground P κ.ord) w) x)).atCond r at v
    rw [list_truth] at v
    exact v
  have t := (imp_at ..).mp ((all_at ..).mp ls (ground P μ.ord)) u d
    (mem_lt (ord_lt_ord.mpr z) u)
  obtain ⟨p',j,f,_,injf⟩ := (some_at ..).mp t u le_rfl
  exact noOnto a k (ontoOfInj (zero_le.trans_lt k)
    (inj_subst (eq_refl _ _) (Value.down _ j e) injf))

theorem below (fl : FirstLimit P κ) (inf : ℵ₀ ≤ κ)
    (m : (x ∈ᴮ ground P κ.ord).atCond p) (l : (limitValue x).atCond p) : False := by
  obtain ⟨q,d,β,k,e⟩ := (mem_ground ..).mp m p le_rfl
  have o : Ordinal.omega0 < β :=
    lt_of_mem (mem_subst (omegaEq q) e (Value.down _ d l.2.1))
  obtain ⟨r,j,μ,h⟩ := fl β o k q
  obtain ⟨w,a⟩ := escape inf (lt_ord.mp k).le h
  exact l.2.2 r (j.trans d) ((le_iSup (fun v : Obj P =>
    truth (bounded false true) (Param.pair x v)) w.val) r
      (a _ _ _ _ (Value.down _ j e) rfl))

end Singular.Wide.First
end
