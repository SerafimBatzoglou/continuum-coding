import Continuum.PathLimits

/-! # A single named extension respecting every active lower requirement -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}

variable {B : Levels P θ ρ} {R : Index ρ → P → Prop}

theorem fit_extension (g : Normal p h B) (t : i < h)
    (v : Fits p B x R) (low : ∀ j q, R j q → j ≤ i)
    (f : Few p θ R) (down : ∀ i q r, r ≤ q → R i q → R i r) :
    ∃ y, Through p i (B i) y ∧ ∀ q ≤ p, ∀ j, R j q → Agree q j x y := by
  let F (_ : Unit) (a : Index θ) (q : P) :=
    ∀ r ≤ q, ∀ j, R j r → Agree r j x (B i a)
  have many (u : Unit) (q) (l : q ≤ p) : ∃ r ≤ q, ∃ a, F u a r := by
    obtain ⟨r,k,j,d,m,b⟩ := fit_bound (g.down l) t
      (x := x) (fun z e => v z (e.trans l)) low (fun z e => f z (e.trans l))
    obtain ⟨s,e,a,y⟩ := m r le_rfl
    exact ⟨s,e.trans k,a,fun z c o w => (y.down c).cut (b z (c.trans e) o w)⟩
  obtain ⟨G,fn,z⟩ := select many (fun _ _ _ _ d m r l => m r (l.trans d))
  let y (j) := traceBit (G ()) (fun a => B i a j)
  have read (q) (l : q ≤ p) (a) (m : (G () a).atCond q) : Agree q i y (B i a) :=
    fun j _ r e => trace_at fn _ (e.trans l) (Value.down _ e m)
  refine ⟨y,?_,?_⟩
  · intro q d
    obtain ⟨r,l,a,m⟩ := (some_at ..).mp (fn.total ()) q d
    exact ⟨r,l,a,read r (l.trans d) a m⟩
  intro q d j w
  apply Agree.dense
  intro s e
  obtain ⟨r,l,a,m⟩ := (some_at ..).mp (fn.total ()) s (e.trans d)
  obtain ⟨u,k,h'⟩ := z () a r m r le_rfl
  have uq := k.trans (l.trans e)
  have old : R j u := down j q u uq w
  exact ⟨u,k.trans l,(h' u le_rfl j old).trans
    (((read r (l.trans (e.trans d)) a m).down k).symm.cut (low j q w))⟩



theorem fit_target (g : Normal p h B) (t : i < h)
    (v : Fits p B x R) (low : ∀ j q, R j q → j < h)
    (f : Few p θ R) (down : ∀ i q r, r ≤ q → R i q → R i r) :
    ∃ y, Through p i (B i) y ∧ ∀ q ≤ p, ∀ j, R j q → Agree q (min j i) x y := by
  let A k q := ∃ j, R j q ∧ min j i = k
  have valid : Fits p B x A := by
    rintro q l _ ⟨j,m,rfl⟩
    exact (g.same _ _ (min_le_left j i) (low _ _ m) q l x).mpr
      ((v q l j m).cut (min_le_left _ _))
  have few : Few p θ A := by
    intro q l
    obtain ⟨r,d,S,sz,a⟩ := f q l
    refine ⟨r,d,(fun j => min j i) '' S,mk_image_le.trans_lt sz,?_⟩
    rintro s k _ ⟨j,m,rfl⟩
    exact mem_image_of_mem _ (a s k j m)
  obtain ⟨y,u,a⟩ := fit_extension g t valid (by
    rintro _ q ⟨j,m,rfl⟩
    exact min_le_right _ _) few (by
      rintro k q r d ⟨j,m,e⟩
      exact ⟨j,down _ _ _ d m,e⟩)
  exact ⟨y,u,fun q l j m => a q l _ ⟨j,m,rfl⟩⟩

end Continuum.Preparation.Batch.Grove
end
