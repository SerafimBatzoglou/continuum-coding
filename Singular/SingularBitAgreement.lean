import SingularDrop
/-! An arbitrary internal book recovers every selector bit, even though
the total forcing adds branches to both sides of each active label. -/
noncomputable section
namespace SingularProduct.Moving
open Continuum Cardinal Ordinal
variable {κ : Cardinal.{0}} {S : Scale κ} {T : Table κ} {Q X : Type} [Preorder Q]
    {A : Book κ (Total S T Q X)} {E : Selector κ Q X} {p q : Total S T Q X}

namespace Book
variable (L : Singular.LocalGround κ) (h : Arithmetic κ) (g : Sound T)
    (sm : #Q ≤ S.width 0) (v : A.Valid S.singular T p) (al : A.internal (E.algebra S T))

include h g sm v al
theorem onlySide {n : ℕ} {x : Index (S.width n)} {b d : Bool}
    (l : q ≤ p) (u : A.live (S.page n x) q)
    (a : (A.side S.singular (S.page n x) b).atCond q)
    (w : (E.flag (S.page n x) S.singular d).atCond q.2) : b = d := by
  let i := S.page n x
  let z := i.key S.singular
  let π := drop S T Q X z d
  let D := branch v l u a
  have inv (j y) : Respects π (· ≤ q) (D.D j y) := by
    intro r t c k e d'
    exact ⟨k,E.respects w (atCell al i j y) r t c k e d'.2⟩
  let D' := descendBranch π (· ≤ q) (fun _ _ k a => k.trans a) le_rfl D inv
  by_contra bad
  have off : (x,b) ∉ remain S z d n := fun k => bad (k.2 rfl)
  exact ruledOut h g sm off D'

include L
theorem agree {z : Index κ} {b d : Bool} (l : q ≤ p)
    (a : (signed (A.bit z) b).atCond q) (w : (signed (E z) d).atCond q.2) : b = d := by
  obtain ⟨n,x,m,rfl⟩ := S.covers L z
  obtain ⟨k⟩ := Index.nonempty (S.htInf n)
  obtain ⟨r,u,y,e⟩ := totalCells h g (sm.trans_lt (S.wideLt 0)) v _ l m k
  exact onlySide h g sm v al (u.trans l) ⟨k,y,e⟩
    ((signed _ b).down u a) ((signed _ d).down u.2 w)

theorem signs (z : Index κ) (b : Bool) (l : q ≤ p) :
    (signed (A.bit z) b).atCond q ↔ (signed (E z) b).atCond q.2 := by
  constructor
  · intro a
    apply (signed (E z) b).regular
    intro t k
    obtain ⟨r,u,d,e⟩ := signDense (E z) t
    have eq := agree L h g sm v al (q := (q.1,r))
      ((show (q.1,r) ≤ q from ⟨le_rfl,u.trans k⟩).trans l)
      ((signed (A.bit z) b).down (show (q.1,r) ≤ q from ⟨le_rfl,u.trans k⟩) a) (d := d) e
    exact ⟨_,u,eq.symm ▸ e⟩
  · intro a
    apply (signed (A.bit z) b).regular
    intro t k
    obtain ⟨r,u,d,e⟩ := signDense (A.bit z) t
    have eq := agree L h g sm v al (u.trans (k.trans l)) e
      ((signed (E z) b).down (u.2.trans k.2) a)
    exact ⟨_,u,eq ▸ e⟩

end Book
end SingularProduct.Moving
end
