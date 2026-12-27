import SingularPages
/-! Absolute recovery of the active pages below any condition satisfying
the local record checks. No bound on the behavior of small trees is needed. -/
noncomputable section
namespace SingularProduct.Moving
open Continuum Cardinal Ordinal Set

namespace Book
variable {κ : Cardinal.{0}} {S : Scale κ} {T : Table κ}
    {Q X : Type} [Preorder Q]
    {A : Book κ (Total S T Q X)} {p q : Total S T Q X}
    (h : Arithmetic κ) (g : Sound T) (sm : #Q < κ)
    (v : A.Valid S.singular T p)

include h g sm v

theorem later (i : Page κ) (l : q ≤ p) :
    ∃ r ≤ q, ∃ j : Page κ, i.width < j.width ∧ A.live j r ∧ j.actual S := by
  obtain ⟨r,k,j,d,u⟩ := v.cofinal (max #Q i.width)
    (max_lt sm (i.little S.singular)) q l
  obtain ⟨w,e,b,f⟩ := signDense (A.bit (j.key S.singular)) r
  have t := Book.branch v (e.trans (k.trans l)) (down e u) (b := b) f
  exact ⟨r,k,j,(max_lt_iff.mp d).2,u,
    high h g j.inf j.lt (max_lt_iff.mp d).1.le (x := j.x) (b := b) t⟩

theorem realPage (i : Page κ) (l : q ≤ p) (u : A.live i q) : i.actual S := by
  obtain ⟨r,k,j,d,e,a⟩ := later h g sm v i l
  rcases v.chain i j r (k.trans l) (down k u) e with x|x
  · exact i.prior x a
  exact (d.not_ge (j.lower x)).elim

theorem noMarker (i : Page κ) (l : q ≤ p) (u : i.actual S) :
    ¬(A.absent i).atCond q := by
  intro d
  obtain ⟨r,k,j,m,e,a⟩ := later h g sm v i l
  exact v.apart i j (i.sorted m.le u a) r (k.trans l) ((A.absent i).down k d) e

theorem marker (i : Page κ) (l : q ≤ p) : (A.absent i).atCond q ↔ ¬i.actual S := by
  refine ⟨fun d u => noMarker h g sm v i l u d,fun no => ?_⟩
  obtain ⟨k⟩ := Index.nonempty (i.inf.trans ((Order.le_succ _).trans (Order.le_succ _)))
  apply (A.absent i).regular
  intro r d
  obtain ⟨w,e,a|⟨y,c⟩⟩ := v.total i k r (d.trans l)
  · exact ⟨w,e,a⟩
  exact (no (realPage h g sm v i (e.trans (d.trans l)) ⟨k,y,c⟩)).elim

theorem totalCells (i : Page κ) (l : q ≤ p) (u : i.actual S) (k : i.N) :
    ∃ r ≤ q, ∃ y, (A.cell i k y).atCond r := by
  obtain ⟨r,d,a|e⟩ := v.total i k q l
  · exact (noMarker h g sm v i (d.trans l) u a).elim
  exact ⟨_,d,e⟩

end Book

namespace Scale
variable {κ : Cardinal.{0}} (S : Scale κ)
def page (n : ℕ) (x : Index (S.width n)) : Page κ :=
  ⟨S.prev n,S.inf n,S.lt n,x⟩
theorem covers (L : Singular.LocalGround κ) (z : Index κ) :
    ∃ n x, (S.page n x).actual S ∧ (S.page n x).key S.singular = z := by
  obtain ⟨n,b⟩ := S.reaches _ (lt_ord.mp (Index.rank_lt z))
  let y : Index (S.width n) := Index.ofOrd _ (lt_ord.mpr b)
  obtain ⟨x,a,c⟩ := S.activeLabels L n y
  refine ⟨n,x,a,Index.rank_inj ?_⟩
  simp only [Page.key,page,Index.rank_ofOrd,c,y]
  exact Index.rank_ofOrd _
end Scale

end SingularProduct.Moving
end
