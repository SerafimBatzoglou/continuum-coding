import SingularWideLaws
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Zone
open Continuum SmallName Internal Language Value Cardinal Godel Ranks
open SingularProduct.Moving (Page Book signed mark signDense)
open BoolSet (name inj name_mem applied groundTest noConst compose compSlot)
open Language.Matrix (add add_none add_some)
open SmallName.Compiled (t_and t_mem t_neg)
variable {κ : Cardinal.{0}} {P : Type} [Preorder P] {α : Type} {p q : P}
    {T : SingularProduct.Moving.Table κ} {Q : Read.Queries} {u : Zone κ}

variable {A : I κ → Value P}
theorem noClash (h : u.LocalChecks T A p) {y z : I κ}
    (l : q ≤ p) (a : (A y).atCond q) (b : (A z).atCond q) :
    ¬u.Inconsistent (pt y) (pt z) := by
  obtain ⟨r,d,t,v⟩ := signDense (A y) q
  exact fun k => h.excludes y y z t r (d.trans l) v ((A y).down d a) ((A z).down d b) (Or.inl k)

theorem sound (h : u.LocalChecks T A p) : (u.read A).Valid u.singular T p := by
  constructor
  · intro d sm q l
    let z : I κ := Continuum.Index.ofOrd d.ord (ord_lt_ord.mpr sm)
    obtain ⟨r,k,y,m,i,e⟩ :=
      h.answers (u.point (.flag z)) (Or.inl ⟨z,rfl⟩) q l
    rcases e with ⟨⟨j,t,g⟩,a,b,c⟩|⟨a,b,d,_⟩
    · have eq : Field.flag z = Field.flag j := u.addressInj g
      cases eq
      obtain rfl : y = u.point (.cell i a b) := pt_inj c
      have lt := Ordinal.toZFSet_mem_toZFSet_iff.mp t
      rw [show Continuum.Index.rank z = d.ord from Continuum.Index.rank_ofOrd _] at lt
      exact ⟨r,k,i,ord_lt_ord.mp lt,a,b,m⟩
    · cases u.addressInj (show u.address (.flag z) = u.address (.cell i a b) from d)
  · intro i k q l
    obtain ⟨r,d,y,m,j,e⟩ :=
      h.answers (u.point (.cell i k k)) (Or.inr ⟨i,k,k,rfl⟩) q l
    rcases e with ⟨⟨z,_,g⟩,_⟩|⟨a,b,e,t⟩
    · cases u.addressInj (show u.address (.cell i k k) = u.address (.flag z) from g)
    · have eq : Field.cell i k k = Field.cell j a b := u.addressInj e
      cases eq
      rcases t with e|⟨w,f⟩
      · obtain rfl : y = u.point (.skip i) := pt_inj e
        exact ⟨r,d,Or.inl m⟩
      obtain rfl : y = u.point (.cell i k w) := pt_inj f
      exact ⟨r,d,Or.inr ⟨w,m⟩⟩
  · rintro i j a q l m ⟨k,y,d⟩
    exact noClash h (y := u.point (.skip i)) (z := u.point (.cell j k y)) l m d
      ⟨i,j,Or.inl ⟨rfl,⟨k,y,rfl⟩,a⟩⟩
  · rintro i j q l ⟨k,y,m⟩ ⟨a,b,d⟩
    by_contra! bad
    exact noClash h (y := u.point (.cell i k y)) (z := u.point (.cell j a b)) l m d
      ⟨i,j,Or.inr ⟨⟨k,y,rfl⟩,⟨a,b,rfl⟩,bad⟩⟩
  · intro i k y j z b q l f a c
    by_contra bad
    exact h.excludes (u.point (.flag (i.key u.singular))) (u.point (.cell i k y))
      (u.point (.cell i j z)) b q l f a c (Or.inr ⟨i,rfl,k,y,j,z,rfl,rfl,bad⟩)

theorem complete (e : u.Exact A p) (h : (u.read A).Valid u.singular T p) :
    u.LocalChecks T A p := by
  refine ⟨e,?_,?_⟩
  · rintro x (⟨z,t⟩|⟨i,k,y,t⟩) q l
    · obtain ⟨r,d,i,m,a,b,f⟩ :=
        h.cofinal _ (lt_ord.mp (Continuum.Index.rank_lt z)) q l
      exact ⟨r,d,u.point (.cell i a b),f,i,Or.inl ⟨⟨z,Ordinal.toZFSet_mem_toZFSet_iff.mpr
        (lt_ord.mpr m),t⟩,a,b,rfl⟩⟩
    obtain ⟨r,d,m|⟨w,a⟩⟩ := h.total i k q l
    · exact ⟨r,d,u.point (.skip i),m,i,Or.inr ⟨k,y,t,Or.inl rfl⟩⟩
    exact ⟨r,d,u.point (.cell i k w),a,i,Or.inr ⟨k,y,t,Or.inr ⟨w,rfl⟩⟩⟩
  · rintro x y z b q l f d m (⟨i,j,w⟩|⟨i,o,k,a,r,v,t,g,bad⟩)
    · rcases w with ⟨e,⟨k,a,r⟩,c⟩|⟨⟨k,a,r⟩,⟨w,v,t⟩,c,g⟩
      · obtain rfl : y = u.point (.skip i) := pt_inj e
        obtain rfl : z = u.point (.cell j k a) := pt_inj r
        exact h.apart i j c q l d ⟨k,a,m⟩
      · obtain rfl : y = u.point (.cell i k a) := pt_inj r
        obtain rfl : z = u.point (.cell j w v) := pt_inj t
        exact (h.chain i j q l ⟨k,a,d⟩ ⟨w,v,m⟩).elim c g
    · obtain rfl : x = u.point (.flag (i.key u.singular)) := pt_inj o
      obtain rfl : y = u.point (.cell i k a) := pt_inj t
      obtain rfl : z = u.point (.cell i r v) := pt_inj g
      exact bad (h.pair i k a r v b q l f d m)

theorem lawAt : (u.laws T A).atCond p ↔ u.Exact A p ∧ (u.read A).Valid u.singular T p :=
  (u.localChecks A p).trans ⟨fun h => ⟨h.exact,sound h⟩,fun h => complete h.1 h.2⟩

end Singular.Wide.Zone
end
