module

public import Continuum.NiceNames

/-! # Descending a name for a coded ordinal along a projection

The new isomorphism need not belong to the lower model.  Match the ranks of
two decisions for the same natural number over compatible projections.
-/

@[expose] public section
namespace Continuum.Bits.Enumeration
open Ordinal Test

variable {P R : Type} [Preorder P] [Preorder R] {p : R}
  {π : Projection R P} {r : Bits P} {i : Mu}
  (a : Enumeration r π p i)

theorem same_position {u v : R} (up : u ≤ p) (vp : v ≤ p)
    {x y : Domain i} {n : ℕ} (hx : a.value x n u) (hy : a.value y n v)
    (co : Compatible (π.proj u) (π.proj v)) : x = y := by
  obtain ⟨t,tu,tv⟩ := co
  obtain ⟨s,su,st⟩ := π.lift _ _ tu
  obtain ⟨w,wv,wt⟩ := π.lift _ _ tv
  have f : a.Match a x y :=
    ⟨u,up,w,wv.trans vp,n,hx,a.stable _ _ _ _ wv hy,wt.trans tu⟩
  have g : a.Match a y x :=
    ⟨v,vp,s,su.trans up,n,hy,a.stable _ _ _ _ su hx,st.trans tv⟩
  exact typein_injective _ (le_antisymm (a.rank_le a _ _ f) (a.rank_le a _ _ g))

def projected (x : Domain i) (n : ℕ) (s : P) :=
  ∀ t ≤ s, ∃ u ≤ p, π.proj u ≤ t ∧ a.value x n u

theorem project_value {u : R} {x : Domain i} {n : ℕ}
    (up : u ≤ p) (val : a.value x n u) : a.projected x n (π.proj u) := by
  intro t tu
  obtain ⟨s,su,st⟩ := π.lift u _ tu
  exact ⟨s,su.trans up,st,a.stable _ _ _ _ su val⟩

theorem together {s : P} {x y : Domain i} {m n : ℕ}
    (hx : a.projected x m s) (hy : a.projected y n s) :
    ∃ u ≤ p, π.proj u ≤ s ∧ a.value x m u ∧ a.value y n u := by
  obtain ⟨u,up,us,h⟩ := hx s le_rfl
  obtain ⟨v,vp,vu,k⟩ := hy _ us
  obtain ⟨w,wu,wv⟩ := π.lift u _ vu
  have wp := wu.trans up
  obtain ⟨b,bw,z,hz⟩ := a.onto w wp n (r.stable _ _ _ wv (a.inside _ vp _ _ k))
  have bp := bw.trans wp
  have bv := (π.mono bw).trans wv
  have eq := a.same_position bp vp hz k ⟨_,le_rfl,bv⟩
  exact ⟨b,bp,bv.trans (vu.trans us),a.stable _ _ _ _ (bw.trans wu) h,eq ▸ hz⟩

def descend (reg : r.Regular) : Enumeration r (Projection.id _) (π.proj p) i where
  value := a.projected
  stable _ _ _ _ le h := fun _ l => h _ (l.trans le)
  total s sp x := by
    obtain ⟨u,up,us⟩ := π.lift _ _ sp
    obtain ⟨v,vu,n,val⟩ := a.total u up x
    exact ⟨_,(π.mono vu).trans us,n,a.project_value (vu.trans up) val⟩
  inside s _ x n h := by
    apply reg
    intro t ts
    obtain ⟨u,up,ut,v⟩ := h t ts
    exact ⟨_,ut,a.inside _ up _ _ v⟩
  onto s sp n h := by
    obtain ⟨u,up,us⟩ := π.lift _ _ sp
    obtain ⟨v,vu,x,val⟩ := a.onto _ up n (r.stable _ _ _ us h)
    exact ⟨_,(π.mono vu).trans us,x,a.project_value (vu.trans up) val⟩
  order s _ x y m n hx hy := by
    constructor
    · intro h
      obtain ⟨u,up,us,l,k⟩ := a.together hx hy
      exact (a.order _ up _ _ _ _ l k).mp (r.stable _ _ _ us h)
    · intro lt
      apply reg
      intro t ts
      obtain ⟨u,up,ut,l,k⟩ := a.together (s := t) (x := x) (y := y) (m := m) (n := n)
        (fun _ g => hx _ (g.trans ts)) (fun _ g => hy _ (g.trans ts))
      exact ⟨_,ut,(a.order _ up _ _ _ _ l k).mpr lt⟩

end Continuum.Bits.Enumeration
