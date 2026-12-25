import Continuum.RaisePaths

/-! # Simultaneous approximations with named levels at a common height -/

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

open scoped Classical


theorem initial (s : Resources P θ ρ) (p : P) (h : Index ρ) :
    ∃ T : Level P θ ρ, Good p h T := by
  obtain ⟨i,_,min⟩ := wellFounded_lt.has_min (univ : Set (Index ρ)) ⟨h,mem_univ h⟩
  have least (j) : i ≤ j := le_of_not_gt (min j (mem_univ _))
  obtain ⟨a⟩ := Index.nonempty s.inf
  let T : Level P θ ρ := fun _ _ => ⊥
  have g : Good p i T := by
    intro j l _ _ _ _ _ q _
    exact ⟨q,le_rfl,a,fun k t => False.elim ((least k).not_gt (t.trans_le l))⟩
  obtain ⟨U,t,_⟩ := raise s g (least h)
  exact ⟨U,t⟩

structure Stage (P : Type) [Preorder P] (θ ρ : Cardinal.{0}) (I : Type) where
  first : P
  height : Index ρ
  support : Set I
  small : #support < ρ
  top : I → Level P θ ρ
  good : ∀ b ∈ support, Good first height (top b)

namespace Stage
variable {a c : Stage P θ ρ I}

structure Ext (a c : Stage P θ ρ I) : Prop where
  first : a.first ≤ c.first
  height : c.height ≤ a.height
  supp : c.support ⊆ a.support
  same : ∀ b ∈ c.support, Equal a.first c.height (c.top b) (a.top b)

instance : Preorder (Stage P θ ρ I) where
  le := Ext
  le_refl _ := ⟨le_rfl,le_rfl,Subset.rfl,fun _ _ _ _ _ => Iff.rfl⟩
  le_trans _ _ _ u v := ⟨u.first.trans v.first,v.height.trans u.height,v.supp.trans u.supp,
    fun b m => ((v.same b m).down u.first).trans ((u.same b (v.supp m)).cut v.height)⟩

def move (a : Stage P θ ρ I) (p : P) (l : p ≤ a.first) : Stage P θ ρ I :=
  ⟨p,a.height,a.support,a.small,a.top,fun b m => (a.good b m).down l⟩

theorem move_le (a : Stage P θ ρ I) (p : P) (l : p ≤ a.first) : a.move p l ≤ a :=
  ⟨l,le_rfl,Subset.rfl,fun _ _ _ _ _ => Iff.rfl⟩

def prior (P : Type) [Preorder P] (θ ρ : Cardinal.{0}) (I : Type) :
    Projection (Stage P θ ρ I) P where
  proj := first
  mono _ _ l := l.first
  lift a p l := ⟨_,a.move_le p l,le_rfl⟩

def blank (θ : Cardinal.{0}) (I : Type) (reg : RegularHeight ρ) (p : P) (h : Index ρ) :
    Stage P θ ρ I :=
  ⟨p,h,∅,mk_lt_aleph0.trans reg.unct,fun _ _ _ => ⊥,fun _ m => False.elim m⟩

theorem onto (reg : RegularHeight ρ) : Function.Surjective (prior P θ ρ I).proj := by
  obtain ⟨o⟩ := Index.nonempty reg.unct.le
  exact fun p => ⟨blank _ _ reg p o,rfl⟩

theorem enlarge (s : Resources P θ ρ) (a : Stage P θ ρ I) (t : a.height ≤ h)
    {S : Set I} (sub : a.support ⊆ S) (sz : #S < ρ) :
    ∃ c ≤ a, c.first = a.first ∧ c.support = S ∧ c.height = h := by
  have ex (b : I) : ∃ T : Level P θ ρ, Good a.first h T ∧
      (b ∈ a.support → Equal a.first a.height (a.top b) T) := by
    by_cases k : b ∈ a.support
    · obtain ⟨U,g,e⟩ := raise s (a.good b k) t
      exact ⟨U,g,fun _ => e⟩
    obtain ⟨U,g⟩ := initial s a.first h
    exact ⟨U,g,fun m => False.elim (k m)⟩
  choose u g e using ex
  exact ⟨⟨a.first,h,S,sz,u,fun b _ => g b⟩,⟨le_rfl,t,sub,e⟩,rfl,rfl,rfl⟩

theorem tall (s : Resources P θ ρ) (reg : RegularHeight ρ) (a : Stage P θ ρ I)
    (b : I) (i : Index ρ) :
    ∃ c ≤ a, c.first = a.first ∧ b ∈ c.support ∧ i < c.height := by
  have := reg.no_max
  obtain ⟨h,t⟩ := exists_gt (max a.height i)
  have sz : #↥(({b} : Set I) ∪ a.support) < ρ :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt reg.unct.le (mk_lt_aleph0.trans reg.unct) a.small)
  obtain ⟨c,l,d,e,z⟩ := enlarge s a ((le_max_left _ _).trans t.le) subset_union_right sz
  exact ⟨c,l,d,e.symm ▸ mem_union_left _ (mem_singleton b),
    ((le_max_right _ _).trans_lt t).trans_eq z.symm⟩

end Stage

end Continuum.Preparation.Batch.Grove
end
