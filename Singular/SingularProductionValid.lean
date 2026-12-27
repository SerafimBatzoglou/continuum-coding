import SingularProduction
noncomputable section
namespace SingularProduct.Moving.Selector
open Continuum Cardinal Ordinal LevelTree
variable {κ : Cardinal.{0}} {S : Scale κ} {T : Table κ} {Q X : Type} [Preorder Q]
    {p q : Total S T Q X} (E : Selector κ Q X) {b : Bool}

theorem node {n : ℕ} {x : Index (S.width n)} {k y : Index (S.height n)}
    (u : E.raw S T (S.page n x) k y p) (f : (E.flag (S.page n x) S.singular b).atCond p.2) :
    (x,b) ∈ (p.1 n).supp ∧ ∃ a : (rows S T n (x,b)).Node,
      a.height = k ∧ a.val = y ∧ (p.1 n).val (x,b) ≤ a := by
  obtain ⟨m,z,e,d,h,a,t,r,l,v⟩ := u
  have mn : m = n := S.prevInj (congrArg Page.a e)
  subst m
  have zx : z = x := by
    have h := congrArg (fun i => Index.rank (Page.x i)) e
    exact Index.rank_inj h
  subst z
  have db : d = b := sameSign h f
  subst d
  exact ⟨l,a,Index.rank_inj t,Index.rank_inj r,v⟩

theorem pair {i : Page κ} {k y j z : i.N}
    (side : ((E.produce S T).side S.singular i b).atCond p)
    (h : ((E.produce S T).cell i k y).atCond p)
    (v : ((E.produce S T).cell i j z).atCond p) :
    Fits (i.tree T b) k y j z := by
  obtain ⟨n,x,rfl⟩ := pageRow (E.live (p := p) (i := i) ⟨k,y,h⟩)
  obtain ⟨r,l,d⟩ := h p le_rfl
  obtain ⟨w,m,u⟩ := v r l
  have f := (E.flag _ _ _).down (m.2.trans l.2) (E.flagAt.mp side)
  obtain ⟨_,a,rfl,rfl,e⟩ := E.node (E.rawDown m d) f
  obtain ⟨_,c,rfl,rfl,t⟩ := E.node u f
  have co : Compatible a c := ⟨_,e,t⟩
  exact ⟨a.mem,fun k => congrArg Node.val (Node.same co k),Node.pred_of_lt co⟩

theorem valid (L : Singular.LocalGround κ) (g : Sound T)
    (p : Total S T Q X) : (E.produce S T).Valid S.singular T p where
  cofinal := by
    intro d l q _
    obtain ⟨n,h⟩ := S.reaches d l
    obtain ⟨z⟩ := Index.nonempty (S.wide n).le
    obtain ⟨x,a,_⟩ := S.activeLabels L n z
    obtain ⟨k⟩ := Index.nonempty (S.htInf n)
    obtain ⟨w,r,y,c⟩ := E.reach g (i := S.page n x) a k q
    exact ⟨w,r,S.page n x,h,k,y,c⟩
  total := by
    intro i k q _
    by_cases a : i.actual S
    · obtain ⟨w,l,h⟩ := E.reach g a k q
      exact ⟨w,l,Or.inr h⟩
    exact ⟨q,le_rfl,Or.inl (E.absentAt.mpr a)⟩
  apart := fun i j e q _ d u => E.absentAt.mp d (i.prior e (E.live u))
  chain := by
    intro i j q _ d u
    rcases le_total i.width j.width with l|l
    · exact Or.inl (i.sorted l (E.live d) (E.live u))
    exact Or.inr (j.sorted l (E.live u) (E.live d))
  pair := fun _ _ _ _ _ _ _ _ => E.pair

end SingularProduct.Moving.Selector
end
