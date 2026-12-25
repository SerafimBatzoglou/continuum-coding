import Continuum.BranchPairs

/-! # Short lists of named choices over the selected branch product -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


variable {R : Type} [Preorder R] {τ : Cardinal.{0}} {G : Ranked R P ρ}
    {a c d : R} {u : Set I}

variable {π : Projection R P}

def ReadLists (θ : Cardinal.{0}) (π : Projection R P) :=
  ∀ {I J : Type}, #I < θ → ∀ (X : I → J → Value R) a,
    (∀ i, (⨆ j, X i j).atCond a) →
    ∃ c ≤ a, ∃ Y : I → J → Value P, (∀ i, (⨆ j, Y i j).atCond (π.proj c)) ∧
      ∀ i j d, d ≤ c → (Y i j).atCond (π.proj d) → (X i j).atCond d

theorem read_lists (s : G.Fuses τ) : ReadLists ρ G.toProjection := by
  intro I J sz X a tot
  obtain ⟨Y,g,e⟩ := array_readings s sz.le X tot
  obtain ⟨c,l,m,n⟩ := e sz id _ le_rfl
  exact ⟨c,l,Y,fun i => Value.down _ m (g i),n⟩

theorem read_finite (π : Projection R P) : ReadLists ℵ₀ π := by
  intro I J sz X a tot
  have small := lt_aleph0_iff_finite.mp sz
  have aux (S : Set I) (h : S.Finite) : ∃ c ≤ a, ∀ i ∈ S, ∃ j, (X i j).atCond c := by
    induction S, h using Set.Finite.induction_on with
    | empty => exact ⟨a,le_rfl,by simp⟩
    | @insert i S _ _ ih =>
      obtain ⟨c,l,m⟩ := ih
      obtain ⟨d,k,j,w⟩ := (some_at ..).mp (tot i) c l
      refine ⟨d,k.trans l,?_⟩
      rintro b (rfl|g)
      · exact ⟨j,w⟩
      obtain ⟨v,y⟩ := m b g
      exact ⟨v,Value.down _ k y⟩
  obtain ⟨c,l,m⟩ := aux Set.univ finite_univ
  choose f g using fun i => m i (mem_univ i)
  refine ⟨c,l,fun i j => Value.const P (j = f i),fun i => pick_at (f i) rfl,?_⟩
  intro i j d e h
  obtain rfl := show j = f i from h
  exact Value.down _ e (g i)

theorem ReadLists.bound (s : ReadLists θ π) (bd : Bounded θ P) : Bounded θ R := by
  intro I J sz F one a
  let X (i : I) (j : Option J) := j.elim (⨆ j, F i j)ᶜ (F i)
  obtain ⟨c,l,Y,g,v⟩ := s sz X a (by
    intro i
    apply (some_at ..).mpr
    intro d _
    obtain ⟨t,k,h|h⟩ := (⨆ j, F i j).casesAt d
    · obtain ⟨r,e,j,m⟩ := (some_at ..).mp h t le_rfl
      exact ⟨r,e.trans k,some j,m⟩
    exact ⟨t,k,none,h⟩)
  obtain ⟨q,d,S,small,w⟩ := Bounded.dense bd sz (p := π.proj c)
    (F := fun i j p => (Y i j).atCond p)
    (fun i => (some_at ..).mp (g i)) (fun _ _ _ _ k => Value.down _ k)
  obtain ⟨r,k,e⟩ := π.lift _ _ d
  refine ⟨r,k.trans l,some ⁻¹' S,
    (mk_preimage_of_injective _ S (Option.some_injective _)).trans_lt small,?_⟩
  intro z h i j m
  obtain ⟨p,b,t,u,n⟩ := w i _ ((π.mono h).trans e)
  obtain ⟨x,f,y⟩ := π.lift _ _ b
  have o := v i t x (f.trans (h.trans k)) (Value.down _ y n)
  cases t with
  | none => exact False.elim ((show (⨆ j, F i j)ᶜ.atCond x from o) x le_rfl
      (pick_at j (Value.down _ f m)))
  | some t =>
    obtain rfl := one i j t x (Value.down _ f m) o
    exact u

end Continuum.Preparation.Batch.Grove
end
