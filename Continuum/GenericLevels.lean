import Continuum.ProjectedPaths

/-! # A simultaneous enumeration of all the generic levels over the adjustments -/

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

variable {τ : Cardinal.{0}}


structure Tree (B : Levels P θ ρ) : Prop where
  good : ∀ p i, Good p i (B i)
  same : ∀ p i j, i ≤ j → Equal p i (B i) (B j)

namespace Stage
variable {a c : Stage P θ ρ I} {b : I}
    {L : Levels (Stage P θ ρ I) θ ρ}

def Displays (b : I) (L : Levels (Stage P θ ρ I) θ ρ) :=
  ∀ a, b ∈ a.support → ∀ i ≤ a.height,
    Equal a i (L i) (projectLevel (prior P θ ρ I) (a.top b))

theorem display (s : Resources P θ ρ) (reg : RegularHeight ρ)
    (b : I) : ∃ L : Levels (Stage P θ ρ I) θ ρ, Displays b L := by
  let F (i : Index ρ) (a : Stage P θ ρ I) (T : Level (Stage P θ ρ I) θ ρ) :=
    b ∈ a.support ∧ i ≤ a.height ∧ T = projectLevel (prior P θ ρ I) (a.top b)
  have many (i : Index ρ) (a : Stage P θ ρ I) : ∃ c ≤ a, ∃ T, F i c T := by
    obtain ⟨c,l,_,u,v⟩ := tall s reg a b i
    exact ⟨c,l,_,u,v.le,rfl⟩
  let D (i) := {a | ∃ T, F i a T}
  choose A sub anti pred using fun i => antichain (D i)
  choose Y w using fun i (x : A i) => sub i x.property
  let L : Levels (Stage P θ ρ I) θ ρ :=
    fun i k j => ⨆ x : A i, cone x.val ⊓ Y i x k j
  have eq (i) (x : A i) (k) : Agree x.val i (L i k) (Y i x k) := by
    intro j _ q d
    constructor
    · intro g
      apply Value.regular
      intro r e
      obtain ⟨z,t,y,f,v⟩ := (some_at ..).mp g r e
      obtain ⟨o,u,m⟩ := f z le_rfl
      have xy : x = y := Subtype.ext (by
        by_contra ne
        exact anti i x.property y.property ne ⟨o,u.trans (t.trans (e.trans d)),m⟩)
      subst y
      exact ⟨z,t,v⟩
    exact fun m => pick_at x ⟨fun _ z => ⟨_,le_rfl,z.trans d⟩,m⟩
  refine ⟨L,fun a m i t => Equal.dense ?_⟩
  intro c l
  obtain ⟨r,d,z⟩ := many i c
  obtain ⟨x,u,y,k,v⟩ := pred i r z
  let o : A i := ⟨x,u⟩
  obtain ⟨n,h,e⟩ := w i o
  have xy := ((equal_bits (eq i o)).down v)
  rw [e] at xy
  have ya := k.trans (d.trans l)
  exact ⟨y,k.trans d,xy.trans
    (((v.same b n).cut h).lift (prior P θ ρ I) |>.trans
      (((ya.same b m).cut t).lift (prior P θ ρ I)).symm)⟩

theorem Displays.tree (u : Displays b L)
    (s : Resources P θ ρ) (cl : (ranked P θ ρ I).Fuses τ) : Tree L := by
  constructor
  · intro a i
    apply Good.dense
    intro c _
    obtain ⟨d,k,_,m,t⟩ := tall s cl.reg c b i
    have g : Good d i (projectLevel (prior P θ ρ I) (d.top b)) :=
      Good.lift cl ((d.good b m).cut t.le)
    exact ⟨d,k,g.change (u d m i t.le).symm⟩
  intro a i j l
  apply Equal.dense
  intro c _
  obtain ⟨d,k,_,m,t⟩ := tall s cl.reg c b j
  exact ⟨d,k,(u d m i (l.trans t.le)).trans ((u d m j t.le).symm.cut l)⟩

end Stage

end Continuum.Preparation.Batch.Grove
end
