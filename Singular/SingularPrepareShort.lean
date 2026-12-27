import SingularPrepareMix
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Prepare
open Continuum Cardinal Set Value Preparation Batch
open SingularProduct (Through RegularIn)
open SingularProduct.Moving.Bound (Possible Hit)
local notation "Ix" => Continuum.Index
variable {P I J Y : Type} [Preorder P] {p q : P}
    {ν Δ μ : Cardinal.{0}} {α β : Ordinal.{0}}


open SingularProduct.Moving.Bound
variable {f : I → Y → Value (Cond P ν Δ)} {u v : Term P ν Δ}

def Decides (p : P) (f : I → Y → Value (Cond P ν Δ)) (i : I) (v : Term P ν Δ) :=
  ∀ q ≤ p, ∃ r ≤ q, ∃ y, (f i y).atCond ⟨r,v⟩

theorem refineOne (fn : FunctionAt f ⟨p,u⟩) (i : I) (v : Term P ν Δ) (l : v ≤ u) :
    ∃ w ≤ v, Decides p f i w := by
  let s := {q : P | q ≤ p ∧ ∃ w, Extends q w v ∧ ∃ y, (f i y).atCond ⟨q,w⟩}
  have denseS (q : P) (k : q ≤ p) : ∃ r ≤ q, r ∈ s := by
    obtain ⟨⟨r,w⟩,a,y,t⟩ := (some_at ..).mp (fn.total i) _ (stronger k l)
    exact ⟨r,a.1,a.1.trans k,w,a.2,y,t⟩
  obtain ⟨A,sub,anti,pred⟩ := antichain s
  choose x h y d using fun a : A => (sub a.property).2
  obtain ⟨w,b,c⟩ := mix anti x h
  refine ⟨w,b,?_⟩
  intro q k
  obtain ⟨r,e,m⟩ := denseS q k
  obtain ⟨a,j,t,lt,la⟩ := pred r m
  exact ⟨t,lt.trans e,y ⟨a,j⟩,(f i _).down
    (show (⟨t,w⟩ : Cond P ν Δ) ≤ ⟨a,x ⟨a,j⟩⟩ from
      ⟨la,fun z g => c ⟨a,j⟩ z (g.trans la)⟩) (d ⟨a,j⟩)⟩

theorem refineAll (reg : RegularIn ν P) (sm : #I < ν) (inf : ℵ₀ ≤ #I)
    (fn : FunctionAt f ⟨p,u⟩) : ∃ w ≤ u, ∀ i, Decides p f i w := by
  apply SingularProduct.meet (through reg sm) inf le_rfl u _ (refineOne fn)
  intro i v w k h q j
  obtain ⟨r,l,y,a⟩ := h q j
  exact ⟨r,l,y,(f i y).down (stronger le_rfl k) a⟩

theorem transfer (reg : RegularIn ν P) (sm : #I < ν) (fn : FunctionAt f ⟨p,u⟩) :
    Transfer f ⟨p,u⟩ p := by
  rcases lt_or_ge (#I) ℵ₀ with l|l
  · exact finiteTransfer fn p l
  obtain ⟨w,k,d⟩ := refineAll reg sm l fn
  let g (i : I) (y : Y) := close fun t : P => (f i y).atCond ⟨t,w⟩
  have yes (r : P) (i : I) (y : Y) (a : (f i y).atCond ⟨r,w⟩) :
      (g i y).atCond r :=
    fun t j => ⟨t,le_rfl,(f i y).down (stronger j le_rfl) a⟩
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro i
    apply (some_at ..).mpr
    intro q a
    obtain ⟨r,b,y,h⟩ := d i q a
    exact ⟨r,b,y,yes r i y h⟩
  · intro q a i x y m n
    obtain ⟨r,b,h⟩ := m q le_rfl
    obtain ⟨t,j,e⟩ := n r b
    exact fn.single _ (stronger (j.trans (b.trans a)) k) i x y
      ((f i x).down (stronger j le_rfl) h) e
  intro R H q a
  obtain ⟨⟨r,v⟩,b,i,y,m,h⟩ := H _ (stronger a k)
  obtain ⟨t,j,z,e⟩ := d i r (b.1.trans a)
  have vt : (⟨t,v⟩ : Cond P ν Δ) ≤ ⟨r,v⟩ := stronger j le_rfl
  have wt : (⟨t,v⟩ : Cond P ν Δ) ≤ ⟨t,w⟩ := ⟨le_rfl,fun s c => b.2 s (c.trans j)⟩
  have eq := fn.single _ (vt.trans (b.trans (stronger a k))) i y z
    ((f i y).down vt m) ((f i z).down wt e)
  exact ⟨t,j.trans b.1,i,z,yes t i z e,eq ▸ h⟩

theorem short (reg : RegularIn ν P) {c : Cond P ν Δ} {R : J → Y → Prop} (sm : #I < ν) :
    Possible I R c ↔ Possible I R c.base := by
  constructor
  · rintro ⟨f,fn,h⟩
    obtain ⟨g,d,e⟩ := transfer reg sm (p := c.base) (u := c.term) fn
    exact ⟨g,d,fun j => e _ (h j)⟩
  exact up (proj P ν Δ)

end Singular.Wide.Prepare
end
