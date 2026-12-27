import SingularSignalAnswer
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Sentence
open Continuum Cardinal Language
variable {α : Type} {W : Type 1}
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open SmallName Internal Value
open Diagram (Token limit book)
open Stage (Listed see)
open Literal (big enough cells levels)
open FiniteHeight.Template.Boolean (truth_sub list_truth)
open SmallName.Compiled (t_mem t_eq t_and t_neg)
open Ladder (lvl)
open Continuum.Index (rank rank_lt ofOrd rank_ofOrd)
open Iteration.Final (Same)
variable {P : Type} [Preorder P] [Nonempty P] {p r : P} {q : Quiz → Obj P}
  {ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁} {A : Listed K limit (book ch) P}

variable {b x y w : Obj P} {i : Token}
open StationaryName (Name)

open Fol
open SingularProduct (Model)
open Singular.Wide.Param (Plateau)
open Stage (TrueHeight)

def close (φ : PiTwo Quiz Out) : Fol.sentence L_ZFC := bd_ex (bd_and Bound.limit (claim φ 0))

theorem close_eq (lev : FiniteLevels P) (cap : Collects K P) (φ : PiTwo Quiz Out) :
    boolean_realize_sentence (_root_.V (Value P)) (close φ) =
      truth φ.relative (fun _ => SmallName.domain K P) := by
  unfold close
  change evalF (P := P) DVec.nil _ = _
  rw [Internal.select _ (ground P K.ord) _ _ (Bound.limitEq lev)]
  exact claim_eq big cap _ _ rfl φ

def Witness (φ : PiTwo Quiz Out) (R : Type) [Preorder R] [Nonempty R] :=
  #R ≤ Order.succ K ∧ Model R ∧ TrueHeight K R ∧ Plateau K R ∧
    truth φ.relative (fun _ => SmallName.domain K R) = ⊤ ∧
    boolean_realize_sentence (_root_.V (Value R)) (close φ) = ⊤

theorem realize (A : Listed K limit (book ch) P) (z : Exact (see A))
    (ht : TrueHeight K P) (u : Plateau K P) : Witness sigma P :=
  ⟨A.small,A.model,ht,u,overH A z,(close_eq (finiteLevels A) (A.cap.mono enough) sigma).trans
    (overH A z)⟩

theorem concrete (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (pow : 2 ^ K = Order.succ K) :
    ∃ (R : Type) (_ord : Preorder R) (_ne : Nonempty R),
      ∃ A : Listed K limit (book ch) R, Exact (see A) ∧ Diagram.Fresh R ∧ Diagram.FullGraph A ∧
        Witness sigma R := by
  obtain ⟨R,o,n,A,z,h,u,v,g⟩ := Diagram.result ch pow
  exact ⟨R,o,n,A,z,v,g,realize A z h u⟩

theorem result :
    (sigma.holds (Rel (Height.At (Order.succ K))) →
       ∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ K → 2 ^ ν = Order.succ K) ∧
    ((2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁ → 2 ^ K = Order.succ K →
      ∃ (R : Type) (_ord : Preorder R) (_ne : Nonempty R), Witness sigma R) := by
  refine ⟨plateau,?_⟩
  intro c g
  obtain ⟨R,o,n,_,_,_,_,h⟩ := concrete c g
  exact ⟨R,o,n,h⟩


end Singular.Signal.Sentence
end
