import Continuum.AdjustedTest

/-! # Coloring by names for collapsed countable prefixes -/

noncomputable section
namespace Continuum.Preparation.Batch.Arrays
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Prescribe
open BooleanTest.Game (left_at right_at pick_at)
variable {P R V : Type} [Preorder P] [Preorder R] {p q : P}
  {a : A (V × Mu)} {s : Set V} {z w : V → Mu → Mu}
  {x y u : V}

variable {m : ℕ} {t : Rows m P} {π : Projection P (A Data)} {v : Vertices} {i j : Mu}

open SmallName Test Language Source Presentation Presented


variable {δ : Mu} {g : Domain → Vertices} {X : Domain → Real P}

def ReadsPrefix (π : Projection P (A Data)) (H : Hits P (height 1) (Initial δ))
    (v : Vertices) (j : Mu) (p : P) :=
  ∃ k, shade k = j ∧ ∃ f, (H.R k f).atCond p ∧
    ∀ z : Vertices → Mu → Mu, (π.proj p).Matches (Function.uncurry z) → cutAt δ z v = f

theorem prefix_dense (π : Projection P (A Data)) (H : Hits P (height 1) (Initial δ))
    (v : Vertices) (p : P) : ∃ q ≤ p, ∃ j, ReadsPrefix π H v j q := by
  obtain ⟨z,_,m⟩ := complete (π.proj p) (countable_singleton v)
  obtain ⟨b,d,_,e⟩ := fixRows m (countable_singleton v) δ
  obtain ⟨q,l,k⟩ := π.lift p b d
  obtain ⟨r,a,j,h⟩ := H.onto (cutAt δ z v) q
  refine ⟨r,a.trans l,shade j,j,rfl,_,h,?_⟩
  intro w y
  exact funext fun i => (e w (y.weaken ((π.mono a).trans k)) v rfl i.val i.property.le).symm

theorem paint (π : Projection P (A Data)) (b : Basis P m 0)
    (g : Domain → Vertices) (p : P) (δ : Mu) :
    ∃ c : Domain → Mu → Value P, FunctionAt c p ∧
      ∀ u v i q, (c u i).atCond q → (c v i).atCond q →
        ∀ z : Vertices → Mu → Mu, (π.proj q).Matches (Function.uncurry z) →
          cutAt δ z (g u) = cutAt δ z (g v) := by
  obtain ⟨H⟩ := palette b δ
  have down (x y q r) (l : r ≤ q) (h : ReadsPrefix π H (g x) y q) :
      ReadsPrefix π H (g x) y r := by
    obtain ⟨j,d,f,k,h⟩ := h
    exact ⟨j,d,f,Value.down _ l k,fun z m => h z (m.weaken (π.mono l))⟩
  obtain ⟨c,h,f⟩ := Grove.select (p := p) (fun x q _ => prefix_dense π H (g x) q) down
  refine ⟨c,h,?_⟩
  intro u v i q hu hv z m
  obtain ⟨a,l,_,e⟩ := fixRows m (D := {g u,g v}) (by simp) δ
  obtain ⟨r,k,d⟩ := π.lift q a l
  obtain ⟨s,t,y⟩ := f _ _ _ hu r k
  obtain ⟨o,w,j,ij,Y,hy,fy⟩ := f _ _ _ hv s (t.trans k)
  obtain ⟨j',ij',Z,hz,fz⟩ := down _ _ _ _ w y
  obtain rfl := shade.injective (ij.trans ij'.symm)
  obtain ⟨z',_,mz⟩ := complete (π.proj o) (countable_singleton (g v))
  have eq (x) (m : x ∈ ({g u,g v} : Set Vertices)) : cutAt δ z x = cutAt δ z' x :=
    funext fun i => e _ (mz.weaken ((π.mono (w.trans t)).trans d)) x m i.val i.property.le
  rw [eq (g u) (by simp),eq (g v) (by simp),fz _ mz,fy _ mz]
  exact H.single _ _ _ _ hz hy

end Continuum.Preparation.Batch.Arrays
end
