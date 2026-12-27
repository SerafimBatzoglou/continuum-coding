import SingularWideSupply
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Param
open Continuum SmallName Internal Language Value Cardinal Godel
open Language.Matrix (block)
variable {κ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P]
    {U E : Type} [Fintype U] [Fintype E]

open SingularProduct.Moving (Stage Scale Wiring Columns Result Sep)
open Shared (joint)
open SmallName.Compiled (t_and t_mem t_neg)
open FiniteHeight.Template.Boolean (truth_sub)
open BooleanTest.Game (left_at right_at)

abbrev Test := Bool ⊕ Bool
abbrev Slots := (Unit ⊕ Test) ⊕ Reply
def key : Slots := .inl (.inl ())
def ask (q : Test) : Slots := .inl (.inr q)
def give (r : Reply) : Slots := .inr r
def phi : Formula Test Reply :=
  let fresh := (Language.Matrix.subset (give .real) (ask (.inl false))).and
    (Language.Matrix.mem (give .real) (ask (.inl true))).neg
  let hit := joint queries Recipe.receipt key (give .escape) (give .index)
    (ask (.inr false)) (ask (.inr true)) (give .witness)
  ⟨(Language.Matrix.omega (ask (.inl false))).imp (fresh.and hit)⟩

def env (k : Obj P) (x : Test → Candidates κ P) (y : Reply → Candidates κ P) :=
  Sum.elim (Sum.elim (fun _ : Unit => k) (Subtype.val ∘ x)) (Subtype.val ∘ y)

theorem bodyValue (inf : ℵ₀ ≤ κ) (cap : Collects κ P)
    (k : Obj P) (x : Test → Candidates κ P) (y : Reply → Candidates κ P) :
    truth phi.body (env k x y) =
      ((x (.inl false)).val =ᴮ ground P Ordinal.omega0)ᶜ ⊔
        ((((y .real).val ⊆ᴮ (x (.inl false)).val) ⊓
          ((y .real).val ∈ᴮ (x (.inl true)).val)ᶜ) ⊓
          truth (joint queries Recipe.receipt key (give .escape) (give .index)
            (ask (.inr false)) (ask (.inr true)) (give .witness)) (env k x y)) := by
  rw [phi,truth_imp,truth_omega _ _ inf cap (x (.inl false)).property,t_and,t_and,
    truth_sub,t_neg,t_mem]
  rfl

theorem answers (inf : ℵ₀ ≤ κ) (cap : Collects κ P) (s : Tickets.Supply κ P) :
    Answered κ (Zone.domain κ P) phi := by
  intro x p
  obtain ⟨q,l,g|g⟩ := Value.casesAt ((x (.inl false)).val =ᴮ ground P Ordinal.omega0) p
  · obtain ⟨r,d,m,z,a,b,h,n,f⟩ := s (x (.inr false)) (x (.inr true)) (x (.inl true)) q
    let y := Transfer.reply m z a b
    refine ⟨r,d.trans l,y,?_⟩
    rw [← env,bodyValue inf cap]
    apply right_at
    refine ⟨⟨?_,n⟩,f _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩
    change (z.val ⊆ᴮ (x (.inl false)).val).atCond r
    rw [bSet.subset_unfold',all_at] at h ⊢
    intro i
    apply (imp_at ..).mpr
    intro w e v
    exact mem_subst (eq_refl _ _) (eq_flip (Value.down _ (e.trans d) g))
      ((imp_at ..).mp (h i) w e v)
  · refine ⟨q,l,fun _ => x (.inl false),?_⟩
    rw [← env,bodyValue inf cap]
    exact left_at g

theorem boolean (inf : ℵ₀ ≤ κ) (cap : Collects κ P) (s : Tickets.Supply κ P) :
    phi.boolean (ground P κ.ord) = ⊤ := by
  rw [claimEq inf cap]
  have h := relative inf cap (answers inf cap s)
  apply top_unique
  intro p _
  apply truth_subst phi.relative (v := pair (SmallName.domain κ P) (Zone.domain κ P))
    (p := p) (by rw [h]; trivial)
  rintro (_|_)
  · exact eq_refl _ _
  · exact eq_trans (Zone.domainEq p) (BoolSet.nameOrd _ p)

theorem forced {S : Scale κ} {T : SingularProduct.Moving.Table κ}
    {R : Type} [Preorder R] {σ : Wiring κ R (Columns κ)} [Nonempty (Stage S T σ)] {u : Zone κ}
    (L : Singular.LocalGround κ) (sep : Sep R) (r : Result S T σ) (sm : #R ≤ S.width 0)
    (c : Literal u S T σ) :
    phi.boolean (ground (Stage S T σ) κ.ord) = ⊤ :=
  boolean S.infκ (Fresh.capacity r sm) (Tickets.supply sep L r sm c)

end Singular.Wide.Param
end
