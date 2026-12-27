import SingularBooleanExact
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.BooleanOrders
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
open FiniteHeight.Transfinite
open SingularProduct.Moving (Stage Scale Wiring Columns select Sep Result)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z U : Obj P} {A B C : Z} {m : Ordinal.{0}}

open Recipe (rankWF childRank)
open Absolute (val val_eq src test entry outputs graph evalExact)
variable {κ : Cardinal.{0}}
theorem valPacked (inf : ℵ₀ ≤ κ) (x : Obj P) (r : Z) (s : Tickets.Small κ r) : Packed κ (val x r) := by
  induction r using rankWF.induction with
  | h r ih =>
    rw [val_eq]
    apply Packed.of_members inf
    · exact (mk_le_of_injective (Subtype.val_injective (p := fun i : Height.Idx r =>
        ∃ a b, (Height.enum r i).val = pr a b))).trans ((Height.at_succ inf _).mp s).self
    · intro i
      exact ih _ (childRank (entry i)) (Height.down (Height.down (Height.down s (entry i))
        (show ({src i} : Z) ∈ pr (src i) (test i) by simp [pr,ZFSet.pair])) (by simp))

theorem graphPacked (inf : ℵ₀ ≤ κ) (a : Obj P) (m : Tickets.Small κ B) :
    Packed κ (outputs a B) ∧ Packed κ (graph a B) := by
  have m := (Height.at_succ inf _).mp m
  refine ⟨Packed.of_family inf _ m.self (fun i => valPacked inf _ _ ((Height.at_succ inf _).mpr (m.mem (Height.enum B i).property))),
    Packed.of_family inf _ m.self ?_⟩
  intro i
  have g := (Height.at_succ inf _).mpr (m.mem (Height.enum B i).property)
  exact Packed.pair inf (packed inf g) (valPacked inf _ _ g)

variable {R : Type} [Preorder R] {S : Scale (aleph m)}
    {T : SingularProduct.Moving.Table (aleph m)} {σ : Wiring (aleph m) R (Columns (aleph m))}
    [Nonempty (Stage S T σ)]

open Tickets (translate descend room objects relation evalAt)
theorem translatedEq (sep : Sep R) (z : Tickets.Name S T σ) (p : Stage S T σ) :
    (z.interpretation =ᴮ val (Tickets.bookName S T σ) (translate z)).atCond p := by
  obtain ⟨I,sz,g,sub,i,rfl⟩ := descend z
  obtain ⟨U,_,tr,m⟩ := room g sz
  let v : Fin 6 → Obj (Stage S T σ) := ![Tickets.bookName S T σ,name _ (translate (g i)),(g i).interpretation,
    name _ U,objects g,relation g]
  exact evalExact 0 1 2 3 4 5 v rfl (evalAt sep 0 1 2 3 4 5 v g tr rfl rfl rfl rfl sub i
    (m i) rfl rfl p)


end Singular.Wide.BooleanOrders
end
