import SingularSignalPaths
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal
open Continuum Cardinal Value Set
local notation "Ix" => Continuum.Index
variable {P R I : Type} [Preorder P] [Preorder R] {π : Projection R P}
    {r : R} {p : P} {ρ : Cardinal.{0}}

local notation "H₁" => Continuum.Index ℵ₁

variable {M : Matrix I P} {f : Path R}

theorem differentDown {x : I} {a : H₁} {s t : R} (l : s ≤ t)
    (h : Different π M f x a t) : Different π M f x a s := by
  obtain ⟨i,j,e,u,v⟩ := h
  exact ⟨i,j,e,Value.down _ l u,Value.down _ (π.mono l) v⟩

theorem excludeStep (F : Fusion M) (cc : π.QuotientCC ℵ₁)
    (cl : SingularProduct.Through ℵ₀ P)
    (bad : ∀ t ≤ r, ∀ x, ¬Agrees π M f t x) (p : P) :
    ∃ q ≤ p, F.height p < F.height q ∧
      ∀ x ∈ F.support p, ∀ t ≤ r, π.proj t ≤ q →
        ∃ v ≤ t, ∃ a < F.height q, Different π M f x a v := by
  obtain ⟨q,b,a,h⟩ := bounded (r := r) cc cl
    (fun x : F.support p => Different π M f x.val) (F.count p) (by
      intro x t l
      by_contra no
      exact bad t l x fun u d i e => no ⟨u,d,i,e⟩) p
  obtain ⟨z,g,k⟩ := F.raise q (max a (F.height p))
  refine ⟨z,g.trans b,lt_of_le_of_lt (le_max_right _ _) k,?_⟩
  intro x e t l m
  obtain ⟨v,j,u,i,y,w,d⟩ := h ⟨x,e⟩ t l (m.trans g)
  exact ⟨v,j,y,w.trans (lt_of_le_of_lt (le_max_left _ _) k),differentDown i d⟩

/-- No unlisted path is possible, even after a quotient with the ccc. -/
theorem listed (h : Through π M f r) (c : Coherent M) (F : Fusion M)
    (cc : π.QuotientCC ℵ₁) (cl : SingularProduct.Through ℵ₀ P) :
    ∃ s ≤ r, ∃ x, Agrees π M f s x := by
  classical
  by_contra! bad
  choose step le inc exclude using excludeStep F cc cl bad
  let g : ℕ → P := Nat.rec (π.proj r) (fun _ p => step p)
  have anti : Antitone g := antitone_nat_of_succ_le fun n => le (g n)
  have mono : StrictMono (F.height ∘ g) := strictMono_nat_of_lt_succ fun n => inc (g n)
  obtain ⟨p,d,a,ha,hp⟩ := F.capture g anti mono
  obtain ⟨s,ls,l⟩ := π.lift r p (d 0)
  obtain ⟨t,m,u,x,hf,hx⟩ := matchNode h ls a
  have b := (π.mono m).trans l
  obtain ⟨q,e,n,y,hy,z⟩ := hp _ b x u hx
  obtain ⟨v,j,k⟩ := π.lift t q e
  have vv := (j.trans m).trans ls
  obtain ⟨w,o,i,hi,diff⟩ := exclude (g n) y hy v vv
    (k.trans (e.trans (b.trans (d (n+1)))))
  exact below h c o vv (hi.trans (ha (n+1))).le
    (Value.down _ j hf) (Value.down _ k z) diff

end Singular.Signal
end
