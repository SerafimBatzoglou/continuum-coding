import SingularBlocksClosed
import SingularLocalExtension
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Blocks
open Continuum Language Cardinal Godel
open Language.Matrix (add add_none add_some)
open Param (Slots Test key ask give phi)
variable {κ : Cardinal.{0}} {α : Type}

open Ordinal
open First (bounded guard noBound band)

open SmallName Internal Value
open BooleanTest.Game (left_at right_at)
open SmallName.Compiled (t_and t_mem)
variable {P : Type} [Preorder P] [Nonempty P] {p : P}
    {β : Ordinal.{0}} {n : ℕ} {μ : Cardinal.{0}}

open First (limitValue limitSubst lowerBand High limitF limitEq)
open SingularProduct (AllReg)
open Fol
variable {x : Obj P} {d : ℕ}

open SingularProduct.Moving

def Forced (n : ℕ) :=
  ∃ T : SingularProduct.Moving.Table (apex n), Sound T ∧ Chosen (singular n) T ∧
  ∃ S : Scale (apex n), ∃ w : Wiring (apex n) Unit (Columns (apex n)),
    BooleanOrders.Witness S T w ∧ SingularProduct.Model (Stage S T w) ∧
    ∃ _ne : Nonempty (Stage S T w),
      (∀ x : Obj (Stage S T w), least n x = (x =ᴮ ground (Stage S T w) (apex n).ord)) ∧
      truth (sentence n).relative (fun _ => SmallName.domain (apex n) (Stage S T w)) = ⊤ ∧
      boolean_realize_sentence (_root_.V (Value (Stage S T w))) (closed n) = ⊤

theorem concrete (L : LocalGround (apex n)) (d : Published (apex n)) : Forced n := by
  obtain ⟨T,g,c,⟨S,w,r,j⟩,_⟩ := BooleanOrders.uniformLocal.2 _ L (singular n) (count n) d
  have a := r.ready
  have ne := a.order.present
  have reg : AllReg (Stage S T w) := fun _ b =>
    a.order.regular _ b (mk_lt_aleph0.trans b.unct)
  have cap := Fresh.capacity a.order a.small
  have t := force cap (Tickets.supply a.sep L a.order a.small a.reads)
  exact ⟨T,g,c,S,w,r,j,ne,unique reg n,t,(closedEq reg cap).trans t⟩

theorem finiteMultiples (n : ℕ) :
    apex n = aleph (ω * (n+1 : Ordinal.{0})) ∧
    (Holds n → (∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ apex n → 2 ^ ν = Order.succ (apex n)) ∧
      Ordering.Both (big n).le) ∧
    (SingularHeight.InL → Published (apex n) → Forced n) ∧
    (Inner.Jech → PowerL (apex n) → Published (apex n) → Forced n) :=
  ⟨height n,consequences,fun L => concrete (LocalGround.ofL L),
    fun t h => concrete (LocalGround.ofPower t (big n).le h)⟩

end Singular.Wide.Blocks
end
