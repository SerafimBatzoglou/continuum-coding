import SingularSignalApplication
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal
open Continuum Cardinal Value Set
local notation "Ix" => Continuum.Index
variable {P R I : Type} [Preorder P] [Preorder R] {π : Projection R P}
    {r : R} {p : P} {ρ : Cardinal.{0}}

local notation "H₁" => Continuum.Index ℵ₁

namespace Stage
open Preparation Sealing BooleanTest
open FiniteHeight (base Points)
open FiniteHeight.Tower.Syntax (first_eq)
open Iteration.Prescribe (compose)
open Iteration.Blocks (Coord block digit slot)

variable {κ τ : Cardinal.{0}} {J : Type}
    {ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁}

open Iteration (Plan Trees)
open Iteration.Prescribe (LabelsAt Combined FinitePart)
open Iteration.Blocks (Entries Writes full)
open Iteration.ListName (prod cohen)
open Preparation.Bottom (Base start trees)
variable {G : Arithmetic (base 0) (base 1)}
variable {V X : Type}
    {U : J → Stem (base 1) → Value P}
    {T : TreesAt G U}
    {pin : Coord κ τ × Bool ↪ J} {A : LabelsAt P V}

open Preparation.Batch.Dense
open StationaryName (Name)
open SingularProduct (Model AllReg)
open SmallName (cert)
open Language
variable {B : Signal.Addresses → Value P}

open SmallName Internal Singular.Wide.Param
variable [Nonempty R]

omit [Nonempty R] in
theorem separated (π : Projection R (Cohen.AddReals (Ix τ))) :
    ∃ f : Ix τ → ℕ → Value R, ∀ i j, i ≠ j → ∀ p : R,
      ∃ q ≤ p, ∃ n, (f i n).atCond q ∧ ((f j n)ᶜ).atCond q := by
  refine ⟨fun i n => pull π (cone (SmallName.one i n)),?_⟩
  intro x y ne p
  obtain ⟨t,l,n,u,v⟩ := Cohen.separate (π.proj p) x y ne
  obtain ⟨q,b,k⟩ := π.lift p t l
  refine ⟨q,b,n,fun r e => ⟨r,le_rfl,e.trans (k.trans ((one_le ..).mpr u))⟩,?_⟩
  intro r m h
  obtain ⟨s,d,a⟩ := h (π.proj r) le_rfl
  have w := (d.trans ((π.mono m).trans k)) (y,n) (by simp [Cohen.supp,v])
  exact Bool.false_ne_true (Option.some.inj ((w.trans v).symm.trans ((one_le ..).mp a)))

theorem powers {e : Coord κ (Order.succ κ) × Bool ↪ J} (F : Finish κ (Order.succ κ) G U e B R) :
    Plateau κ R := by
  have h : Enumerates R κ (Order.succ κ) := by
    refine ⟨F.outputs,fun Y p => ?_⟩
    obtain ⟨b,rfl⟩ := F.onto Y
    exact ⟨p,le_rfl,b,fun _ _ _ => Iff.rfl⟩
  obtain ⟨f,d⟩ := separated F.reals
  exact fun _ lo hi => ⟨compare_upper (h.smaller hi),lower_of_reals lo f d⟩

def TrueHeight (κ : Cardinal.{0}) (R : Type) [Preorder R] [Nonempty R] :=
  ∀ x : Obj R, ∀ r, (x ∈ᴮ domain κ R).atCond r ↔ HereditaryAt κ x r

theorem actual (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (h : ℵ_ 2 ≤ κ) (eq : 2 ^ κ = Order.succ κ)
    (L : Data (Ix (Order.succ κ)) (Source ch κ (Order.succ κ))) :
    ∃ (R : Type) (_ord : Preorder R) (_ne : Nonempty R),
      ∃ F : Listed κ (Order.succ κ) L R, Exact (see F) ∧ TrueHeight κ R ∧ Plateau κ R := by
  have i := (aleph0_le_aleph _).trans h
  have r : RegularHeight (Order.succ κ) := ⟨isRegular_succ i,i.trans_lt (Order.lt_succ _)⟩
  have pow : Order.succ κ ^ κ = Order.succ κ := by rw [← eq,← power_mul,mul_eq_self i]
  have := Continuum.Index.nonempty r.unct.le
  obtain ⟨Q,o,n,F,t⟩ := stage ch h (Order.lt_succ _) r pow (mk_ord_toType _).le L
  exact ⟨Q,o,n,F,t,domain_characterization i (F.cap.mono (Size.aleph12.trans h)),powers F⟩

end Stage
end Singular.Signal
end
