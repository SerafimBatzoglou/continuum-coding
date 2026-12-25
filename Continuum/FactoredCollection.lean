import Continuum.LocalCollection
import Continuum.RelativeRoom

/-! # Local collection at every infinite cardinal throughout the tower -/

namespace Continuum.Preparation
open Cardinal Set FiniteHeight
variable {κ μ : Cardinal.{0}} {P R I : Type} [Preorder P] [Preorder R] {m : ℕ}

theorem Factored.collects (f : Factored m R) : Collects κ R := by
  intro μ _ inf I size s p
  rcases le_or_gt (base m) μ with l|l
  · have h : AntichainBound μ R := fun t g =>
      (Order.lt_succ_iff.mp ((f.high.thin g).trans_eq (FiniteHeight.succ m).symm)).trans l
    exact h.collects μ le_rfl inf I size s p
  let ν := Order.succ μ
  have reg : RegularHeight ν := ⟨isRegular_succ inf,inf.trans_lt (Order.lt_succ _)⟩
  obtain ⟨P,_,π,cl,cc⟩ := f.below ν (Order.succ_le_iff.mpr l) reg
  choose T sub anti pred using fun i => antichain (s i)
  let D (i : I) (q : P) := ∃ u : Set (T i), #u < ν ∧
    ∀ x : T i, Compatible q (π.proj x.val) → x ∈ u
  obtain ⟨q,l,h⟩ := Batch.together reg cl (size.trans_lt (Order.lt_succ _)) (π.proj p) D
    (fun i t _ => restrict_anti reg cl cc (anti i) t) (by
      rintro i a b k ⟨u,z,h⟩
      exact ⟨u,z,fun x ⟨v,m,n⟩ => h x ⟨v,m.trans k,n⟩⟩)
  choose U small ok using h
  obtain ⟨b,k,g⟩ := π.lift p q l
  refine ⟨b,k,fun i => Subtype.val '' U i,?_,?_,?_⟩
  · rintro i _ ⟨x,_,rfl⟩
    exact sub i x.property
  · exact fun i => mk_image_le.trans (Order.lt_succ_iff.mp (small i))
  · intro i r d m
    obtain ⟨u,z,v,a,e⟩ := pred i r m
    exact ⟨u,⟨⟨u,z⟩,ok i ⟨u,z⟩ ⟨π.proj v,(π.mono (a.trans d)).trans g,π.mono e⟩,rfl⟩,
      v,a,e⟩

end Continuum.Preparation
