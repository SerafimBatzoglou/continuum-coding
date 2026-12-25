import Continuum.SelectedOrder

/-! # Lower bounds in the product on the selected coordinates -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing
variable {β θ ρ κ μ : Cardinal.{0}} {P R I : Type} [Preorder P] [Preorder R]
    {A : Arithmetic θ ρ} {Z : I → Stem ρ → Value P}
    {π : Projection R P} {C : I → Value R}

namespace PickOrder
open Stem

theorem lower_node {J : Type} (t : TreesAt A Z) (i : I) (s : J → Stem ρ)
    (small : #J < θ) (dir : Directed (· ≥ ·) s) (p : P)
    (ok : ∀ j, (Z i (s j)).atCond p) :
    ∃ q ≤ p, ∃ b, (Z i b).atCond q ∧ ∀ j, b ≤ s j := by
  obtain ⟨h,bound⟩ := A.high.strict_bound (small.trans A.lt) (fun j => (s j).ht)
  obtain ⟨q,l,a,d,f⟩ := t.initial p i h
  have sub : range s ⊆ a.body := by
    rintro _ ⟨j,rfl⟩
    exact (f q le_rfl _ (bound j).le).mp (Value.down _ l (ok j))
  have ch : Chain (range s) := by
    rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ le
    obtain ⟨u,x,y⟩ := dir j k
    exact x.2.compare y.2 le
  obtain ⟨z,hz,fit⟩ := a.closed _ (mk_range_le.trans_lt small) ch fun _ m => sub m
  exact ⟨q,l,cut z h,(f q le_rfl _ le_rfl).mpr (Approx.project hz d),
    fun j => (fit _ (mem_range_self j)).above (bound j).le⟩

theorem over (t : TreesAt A Z) (reg : RegularHeight θ) (cl : ShortClosed θ R) :
    (previous (θ := θ) (π := π) (Z := Z) (C := C)).ClosedOver θ := by
  intro i f a p l
  let u := ⋃ j, (f j).supp
  have small : #u < θ := (card_iUnion_lt_iff_forall_of_isRegular reg.reg (Index.small i)).mpr
    (fun j => (f j).small)
  let J (v : u) := {j | v.val ∈ (f j).supp}
  let s (v : u) (j : J v) := (f j.val).node ⟨v.val,j.property⟩
  have anti (v : u) : Antitone (s v) := by
    intro j k h
    exact ((a (show j.val ≤ k.val from h)).2 v.val j.property).choose_spec
  let D (v : u) (r : R) := ∃ b, (Z v.val b).atCond (π.proj r) ∧ ∀ j, b ≤ s v j
  have many (v : u) (r : R) (k : r ≤ p) : ∃ w ≤ r, D v w := by
    obtain ⟨q,d,b,m,n⟩ := lower_node t v.val (s v)
      ((mk_set_le _).trans_lt (Index.small i)) (anti v).directed_ge (π.proj r)
      (fun j => Value.down _ (π.mono (k.trans (l j.val))) ((f j.val).valid ⟨_,j.property⟩))
    obtain ⟨w,e,g⟩ := π.lift _ _ d
    exact ⟨w,e,b,Value.down _ g m,n⟩
  obtain ⟨r,k,h⟩ := Batch.together reg cl small p D many (by
    rintro v x y d ⟨b,m,n⟩
    exact ⟨b,Value.down _ (π.mono d) m,n⟩)
  choose b m n using h
  have active (v : u) : (C v.val).atCond r := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp v.property
    exact Value.down _ (k.trans (l j)) ((f j).active ⟨_,hj⟩)
  refine ⟨⟨r,u,small,b,active,m⟩,k,fun j => ⟨k.trans (l j),fun w hw => ?_⟩⟩
  have c : w ∈ u := mem_iUnion.mpr ⟨j,hw⟩
  exact ⟨c,n ⟨w,c⟩ ⟨j,hw⟩⟩

end PickOrder

end Continuum.Preparation
end
