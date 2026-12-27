import SingularWideEval
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Tickets
open Continuum SmallName Internal Language Value Cardinal Godel
open SingularProduct.Moving (Tag Scale Wiring Columns Stage Book signed select Sep)
open Recipe (decision demand fires activeM activeAt unfoldFires joinEmpty joinOne joinTwo)
variable {κ : Cardinal.{0}} {S : Scale κ} {T : SingularProduct.Moving.Table κ}
    {R : Type} [Preorder R] {σ : Wiring κ R (Columns κ)}
    {α : Type} {U B D : Z}

open BoolSet Recipe Read
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem)
variable [Nonempty (Stage S T σ)] {I J : Type} {p : Stage S T σ}

theorem atHeight (inf : ℵ₀ ≤ κ) (A x : Height.H (Order.succ κ)) :
    (∃ w, (coversM Slot.k Slot.x Slot.w).eval (Rel (Small κ)) (slots A x x w)) ↔
      ClassOf A.val x.val := by
  have general (w : Height.H (Order.succ κ)) :
      (coversM Slot.k Slot.x Slot.w).eval (Rel (Small κ)) (slots A x x w) ↔
      coverTest.eval (Rel (Small κ)) (Sum.elim (duoArgs A x) (fun _ => w)) := by
    rw [Language.Matrix.absolute (closedAt _),Language.Matrix.absolute (closedAt _)]
    simp only [coverTest,coversEval,Function.comp_apply,slots,Sum.elim_inl,Sum.elim_inr,duoArgs]
  exact (exists_congr general).trans (condensation inf _ _)

theorem traceOf (inf : ℵ₀ ≤ κ) (L : Singular.LocalGround κ) (r : Z) (h : Small κ r) :
    ∃ t : Z, Small κ t ∧ run origin ∅ r r t := by
  let x : Height.H (Order.succ κ) := ⟨_,h⟩
  let E : Height.H (Order.succ κ) := ⟨∅,smallEmpty inf⟩
  obtain ⟨t,f⟩ := (atHeight inf E x).mpr (L r h)
  have eq : Subtype.val ∘ slots E x x t = slots (∅ : Z) r r t.val := by
    funext i
    cases i <;> rfl
  refine ⟨t.val,t.property,(originEval ..).mpr ⟨rfl,?_⟩⟩
  rw [← eq]
  exact (Language.Matrix.absolute (closedAt _) _ _).mp f

theorem coreAt (sep : Sep R) (a x r w : α) (v : α → Obj (Stage S T σ)) (g : I → Name S T σ)
    (tr : U.IsTransitive) (ha : v a = bookName S T σ)
    (sub : ∀ i, children g (g i)) (i : I) (m : translate (g i) ∈ U)
    (hr : v r = name _ (translate (g i))) (hx : v x = (g i).interpretation)
    (hu : (name _ U ∈ᴮ v w).atCond p) (hd : (objects g ∈ᴮ v w).atCond p)
    (hf : (relation g ∈ᴮ v w).atCond p) :
    (truth (core a x r w) v).atCond p := by
  unfold core
  refine witnessAt _ _ _ _ hu (witnessAt _ _ _ (objects g) hd
    (witnessAt _ _ _ (relation g) hf ?_))
  let k := fun j : α => some (some (some j))
  let l := add (add (add v (name _ U)) (objects g)) (relation g)
  exact evalAt sep (k a) (k r) (k x) (some (some none)) (some none) none l g tr rfl ha
    rfl rfl sub i m hr hx p

theorem receiptAt (sep : Sep R) (l : Singular.LocalGround κ) (z : Name S T σ) :
    ∃ h : Candidates κ (Stage S T σ), ∀ p : Stage S T σ,
      (truth receipt (slots (bookName S T σ) z.interpretation z.interpretation h.val)).atCond p := by
  obtain ⟨I,sz,g,sub,i,rfl⟩ := descend z
  obtain ⟨U,small,tr,m⟩ := room g sz
  obtain ⟨t,st,ok⟩ := traceOf S.infκ l _ (translated (g i))
  have inf : ℵ₀ ≤ κ := S.infκ
  let ground (r : Z) (s : Small κ r) : Candidates κ (Stage S T σ) :=
    ⟨name _ r,packed inf s⟩
  let E := ground ∅ (smallEmpty inf)
  let D := ground t st
  let R := ground _ (translated (g i))
  let W := ground U small
  let B : Candidates κ (Stage S T σ) := ⟨_,(bagSize g sz).1⟩
  let F : Candidates κ (Stage S T σ) := ⟨_,(bagSize g sz).2⟩
  let six : Fin 6 → Candidates κ (Stage S T σ) := ![E,D,R,W,B,F]
  let h : Candidates κ (Stage S T σ) :=
    ⟨family (Subtype.val ∘ six),Packed.of_family inf _ (mk_lt_aleph0.le.trans inf)
      (fun j => (six j).property)⟩
  refine ⟨h,?_⟩
  intro p
  have inc := fun j => family_entry (Subtype.val ∘ six) j p
  unfold receipt resultM
  refine witnessAt _ _ _ (name _ ∅) (inc 0) (witnessAt _ _ _ (name _ t) (inc 1)
    (witnessAt _ _ _ (name _ (translate (g i))) (inc 2) ?_))
  rw [t_and,inf_at,applied]
  constructor
  · simp only [add_some,add_none,groundTest]
    exact ok
  · apply coreAt sep _ _ _ _ _ g tr _ sub i (m i)
    · rfl
    · rfl
    · exact inc 3
    · exact inc 4
    · exact inc 5
    · rfl

theorem covers (sep : Sep R) (l : Singular.LocalGround κ) (cap : Collects κ (Stage S T σ))
    (x : Candidates κ (Stage S T σ)) (p : Stage S T σ) :
    ∃ q ≤ p, ∃ h : Candidates κ (Stage S T σ),
      (truth receipt (slots (bookName S T σ) x.val x.val h.val)).atCond q := by
  have m := x.property.in_domain (S.infκ) cap le_rfl p
  obtain ⟨q,k,z,eq⟩ := (family_mem ..).mp m p le_rfl
  obtain ⟨h,u⟩ := receiptAt sep l z.name
  refine ⟨q,k,h,truth_subst _ (u q) ?_⟩
  intro j
  cases j
  · exact eq_refl _ _
  · exact eq_flip eq
  · exact eq_flip eq
  · exact eq_refl _ _


end Singular.Wide.Tickets
end
