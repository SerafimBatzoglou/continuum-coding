import Continuum.UnusedCoordinates

/-! # Preserving closure at short levels using only short lists of labels -/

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

theorem Good.short_lift (rd : ReadLists θ π) (g : Good (π.proj a) h T) :
    Good a h (projectLevel π T) := by
  intro i l sh c k x m
  obtain ⟨S,sz,sub,co⟩ := sh
  apply Through.dense
  intro d u
  let D (j : S) b := samePath j.val x (project π (T b))
  have tot (j : S) : (⨆ b, D j b).atCond d := by
    apply (some_at ..).mpr
    intro t v
    obtain ⟨z,e,b,n⟩ := m _ (sub _ j.property) t (v.trans u)
    exact ⟨z,e,b,samePath_at.mpr n⟩
  obtain ⟨r,e,Y,f,w⟩ := rd sz D d tot
  let A j y p := ∃ b : S, ∃ o, b.val = j ∧ T o = y ∧ (Y b o).atCond p
  have good : Prefixes (π.proj r) i T A := by
    refine ⟨?_,?_,?_,?_⟩
    · rintro _ _ p q v ⟨b,o,rfl,rfl,n⟩
      exact ⟨b,o,rfl,rfl,Value.down _ v n⟩
    · rintro _ _ p ⟨b,o,rfl,rfl,n⟩
      exact (sub _ b.property).le
    · rintro p _ _ _ ⟨b,o,rfl,rfl,n⟩
      exact .entry _ _ _ _
    rintro p y _ _ _ _ ⟨b,o,rfl,rfl,n⟩ ⟨b',o',rfl,rfl,n'⟩
    apply Agree.dense
    intro q z
    obtain ⟨v,t,j⟩ := π.lift r q (z.trans y)
    have h := samePath_at.mp (w b o v t (Value.down _ (j.trans z) n))
    have h' := samePath_at.mp (w b' o' v t (Value.down _ (j.trans z) n'))
    exact ⟨_,j,agree_iff.mp ((h.symm.cut (min_le_left _ _)).trans
      (h'.cut (min_le_right _ _)))⟩
  have y (j : S) : Through (π.proj r) j.val T (unite A) ∧
      Agree r j.val x (project π (unite A)) := by
    constructor
    · intro p d
      obtain ⟨q,v,b,n⟩ := (some_at ..).mp (f j) p d
      exact ⟨q,v,b,good.agree (v.trans d) ⟨j,b,rfl,rfl,n⟩⟩
    apply Agree.dense
    intro z v
    obtain ⟨q,y,b,n⟩ := (some_at ..).mp (f j) _ (π.mono v)
    obtain ⟨t,o,u⟩ := π.lift _ _ y
    have tr := o.trans v
    have h := samePath_at.mp (w j b t tr (Value.down _ u n))
    exact ⟨t,o,h.trans (agree_iff.mpr (good.agree (π.mono tr)
      ⟨j,b,rfl,rfl,Value.down _ u n⟩).symm)⟩
  have z : Through (π.proj r) i T (unite A) := by
    apply g i l ⟨S,sz,sub,co⟩ _ (π.mono (e.trans (u.trans k)))
    intro j t
    obtain ⟨b,o,n⟩ := co _ t
    exact (y ⟨b,o⟩).1.cut n
  by_cases last : ∃ b ∈ S, ∀ j ∈ S, j ≤ b
  · obtain ⟨b,o,n⟩ := last
    have gap (j) (t : j < i) : j ≤ b := by
      obtain ⟨k,d,v⟩ := co j t
      exact v.trans (n k d)
    have ex : ∃ t ≤ r, ∃ v, (lit (x b) v).atCond t := by
      obtain ⟨t,h,m|m⟩ := (x b).casesAt r
      · exact ⟨t,h,true,m⟩
      exact ⟨t,h,false,m⟩
    obtain ⟨t,d,v,n⟩ := ex
    have z' : Through (π.proj t) i T (child (unite A) b v) := by
      apply g i l ⟨S,sz,sub,co⟩ _ (π.mono (d.trans (e.trans (u.trans k))))
      intro j t'
      exact (((y ⟨b,o⟩).1.down (π.mono d)).change (child_before _ _ _ v)).cut (gap j t')
    have eq : Agree t i x (project π (child (unite A) b v)) := by
      intro j lt
      rcases (gap j lt).eq_or_lt with rfl|jb
      · intro c h
        change _ ↔ (child (unite A) j v j).atCond (π.proj c)
        rw [child,ite_eq_left rfl]
        cases v
        · exact ⟨fun w => False.elim (n _ h w),fun w => False.elim (Bool.false_ne_true w)⟩
        exact ⟨fun _ => rfl,fun _ => Value.down _ h n⟩
      exact (((y ⟨b,o⟩).2.down d).trans
        (agree_iff.mpr (child_before _ _ _ v))) j jb
    exact ⟨t,d.trans e,(through_iff.mpr z').change eq.symm⟩
  have v : Agree r i x (project π (unite A)) := by
    intro j t
    obtain ⟨b,o,n⟩ := co j t
    have ex : ∃ k ∈ S, b < k := by
      by_contra! d
      exact last ⟨b,o,d⟩
    obtain ⟨k,u,v⟩ := ex
    exact (y ⟨k,u⟩).2 j (n.trans_lt v)
  exact ⟨r,e,(through_iff.mpr z).change v.symm⟩



theorem Tree.short_lift {B : Levels P θ ρ} (g : Tree B) (rd : ReadLists θ π) :
    Tree (moveTree π B) :=
  ⟨fun a i => (g.good (π.proj a) i).short_lift rd,fun _ i j t => (g.same _ i j t).lift π⟩

end Continuum.Preparation.Batch.Grove
end
