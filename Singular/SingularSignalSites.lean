import SingularSignalCorrect
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Prescription
open Continuum Cardinal Value Set Preparation Preparation.Batch
open BooleanTest StationaryName Iteration.Prescribe
open Preparation.Batch.Arrays
local notation "height" => Continuum.Preparation.Batch.height
local notation "Ix" => Continuum.Index
variable {P R V I J X Y : Type} [Preorder P] [Preorder R] {p q : P}
    {ρ : Projection R P} {m : ℕ}
    {ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁}

abbrev Place := Ix (height 1)
abbrev Site := Place × Place × Bool
def pairAt : Place × Place ↪ Place :=
  let C := Packing.coord (height_reg 0).unct.le
  (C.pair C).rank

def lift : Ix ℵ₁ ↪ Place := Packing.lift Arrays.first_card.ge
def num : ℕ ↪ Place := Packing.nat (height_reg 0).unct.le
def node (a : Ix ℵ₁) (u : ℕ) := pairAt (lift a,num u)
def tuple (x : Fin 4 → ℕ) :=
  pairAt (pairAt (num (x 0),num (x 1)),pairAt (num (x 2),num (x 3)))

theorem node_unique {a b : Ix ℵ₁} {u v : ℕ} (h : node a u = node b v) :
    a = b ∧ u = v :=
  ⟨lift.injective (Prod.mk.inj (pairAt.injective h)).1,
    num.injective (Prod.mk.inj (pairAt.injective h)).2⟩

theorem tuple_unique : Function.Injective tuple := by
  intro x y e
  obtain ⟨h,k⟩ := Prod.mk.inj (pairAt.injective e)
  obtain ⟨a,b⟩ := Prod.mk.inj (pairAt.injective h)
  obtain ⟨c,d⟩ := Prod.mk.inj (pairAt.injective k)
  funext i
  fin_cases i
  · exact num.injective a
  · exact num.injective b
  · exact num.injective c
  exact num.injective d

def site : Signal.Addresses ↪ Site where
  toFun
    | .inl (a,b,u,v) => (node a u,node b v,false)
    | .inr (a,x,k) => (node a k,tuple x,true)
  inj' := by
    rintro (⟨a,b,u,v⟩|⟨a,x,k⟩) (⟨c,d,m,n⟩|⟨c,y,t⟩) e
    · obtain ⟨h,s⟩ := Prod.mk.inj e
      obtain ⟨rfl,rfl⟩ := node_unique h
      obtain ⟨rfl,rfl⟩ := node_unique (Prod.mk.inj s).1
      rfl
    · exact Bool.false_ne_true (Prod.mk.inj (Prod.mk.inj e).2).2 |>.elim
    · exact Bool.false_ne_true (Prod.mk.inj (Prod.mk.inj e).2).2.symm |>.elim
    obtain ⟨h,s⟩ := Prod.mk.inj e
    obtain ⟨rfl,rfl⟩ := node_unique h
    obtain rfl := tuple_unique (Prod.mk.inj s).1
    rfl

def location : Signal.Addresses ↪ Place := site.trans (Batch.triple 0)
def label (u : Signal.Addresses) (b : Bool) : Mu := Arrays.tag (location u) b

def rows (B : Signal.Addresses → Value P) : Batch.Rows 0 P :=
  ⟨fun i => match i with
    | 0 => fun a b c => Function.extend site B (fun _ => ⊥) (a,b,c)
    | _+1 => fun _ _ _ => ⊥,
    fun _ _ _ _ _ => ⊥⟩

theorem literal (B : Signal.Addresses → Value P) (u : Signal.Addresses) :
    (rows B).key (location u) = B u := by
  change (rows B).key (Batch.triple 0 (site u)) = _
  rw [Batch.Rows.key_at]
  exact site.injective.extend_apply B (fun _ => ⊥) u

end Singular.Signal.Prescription
end
