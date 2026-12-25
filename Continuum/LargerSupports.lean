import Continuum.RelativeRoom

/-! # Retaining the first root when the colors require larger supports -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value Sealing
variable {θ ρ : Cardinal.{0}} {P R V X Y : Type} [Preorder P] [Preorder R]
    {p q : P} {r : R} {s : X → Set V} {idx : X → Index ρ}
    {W : X → R → Prop} {root : Set V} {π : Projection R P}

theorem Room.separate (h : Room θ s idx W root r) (A : Arithmetic θ ρ)
    (down : ∀ x a b, b ≤ a → W x a → W x b) (cl : ShortClosed ρ R) (small : ∀ x, #(s x) < θ) :
    ∃ H : X → R → Prop, Abundant idx H r ∧
      (∀ x t, H x t → W x t ∧ root ⊆ s x) ∧
      ∀ x y t u, H x t → H y u → Compatible t u → idx x < idx y → s x ∩ s y ⊆ root := by
  obtain ⟨F,history⟩ := h.rows A cl small
  have high (i : Index ρ) (a : (F i).row.dom) : i ≤ idx ((F i).val a) := by
    induction i using WellFounded.induction (wellFounded_lt (α := Index ρ)) with
    | h i ih =>
      by_contra! l
      let k := idx ((F i).val a)
      obtain ⟨b,m,c,d,e⟩ := (F k).row.pred a.val
        (((F i).row.active a).trans ((Projection.id R).mono ((F i).row.below a)))
      exact ((ih k l ⟨b,m⟩).not_gt (history k i l ⟨b,m⟩ a ⟨c,e,d⟩).1)
  let H (x : X) (t : R) := ∃ (i : Index ρ) (a : (F i).row.dom), t ≤ a.val ∧ (F i).val a = x
  refine ⟨H,?_,?_,?_⟩
  · intro t l b
    obtain ⟨a,m,c,u,v⟩ := (F b).row.pred t l
    exact ⟨c,u,_,⟨b,⟨a,m⟩,v,rfl⟩,high _ _⟩
  · rintro _ _ ⟨i,a,d,rfl⟩
    exact ⟨down _ _ _ d ((F i).ok a),(F i).contains a⟩
  · rintro _ _ _ _ ⟨i,a,t,rfl⟩ ⟨j,b,u,rfl⟩ ⟨v,d,e⟩ lt
    have c : Compatible a.val b.val := ⟨v,d.trans t,e.trans u⟩
    rcases lt_trichotomy i j with l|rfl|l
    · exact (history _ _ l a b c).2
    · have eq : a = b := Subtype.ext (by
        by_contra ne
        exact (F i).row.anti a.property b.property ne c)
      exact (lt.ne (congrArg (idx ∘ (F i).val) eq)).elim
    · exact (lt.asymm (history _ _ l b a ⟨v,e.trans u,d.trans t⟩).1).elim



theorem Room.enlarge (h : Room θ s idx W root r) (A : Arithmetic θ ρ)
    (f : Factors ρ R) (down : ∀ x a b, b ≤ a → W x a → W x b)
    (small : ∀ x, #(s x) < θ) (bigger : X → Set Y) (size : ∀ x, #(bigger x) < θ)
    (e : V → Y) (agree : ∀ x, s x = e ⁻¹' bigger x) :
    ∃ t ≤ r, ∃ U : Set Y, #U < θ ∧ root = e ⁻¹' U ∧ Room θ bigger idx W U t := by
  obtain ⟨P,_,π,cl,cc⟩ := f
  let D (x : X) (p : P) := ∃ a ≤ r, W x a ∧ p ≤ π.proj a
  have m : Room θ s idx D root (π.proj r) := by
    intro p l i U sm
    obtain ⟨t,k,x,⟨a,d,g,v⟩,n,u,w⟩ := h.over π p l i U sm
    exact ⟨π.proj a,v.trans k,x,⟨a,d,g,le_rfl⟩,n,u,w⟩
  obtain ⟨H,ab,ok,apart⟩ := m.separate A
    (fun _ _ _ l ⟨a,d,g,v⟩ => ⟨a,d,g,l.trans v⟩) cl small
  obtain ⟨p,_,U,sm,room⟩ := root_search A cl ab size
  obtain ⟨i⟩ := Index.nonempty A.high.unct.le
  have z : #(∅ : Set Y) ≤ θ := by simp
  let _ := A.high.no_max
  obtain ⟨v,l,x,g,_,u,_⟩ := room p le_rfl i ∅ z
  obtain ⟨b',lt'⟩ := exists_gt (idx x)
  obtain ⟨w,k,y,j,o,a,_⟩ := room v l b' ∅ z
  have cover : root ⊆ e ⁻¹' U := by
    intro d hd
    obtain ⟨v,_,y,m,_,_,a⟩ := room p le_rfl i {e d} (by
      rw [mk_singleton]; exact one_le_aleph0.trans A.reg.aleph0_le)
    have h := (ok _ _ m).2 hd
    rw [agree] at h
    exact a ⟨h,rfl⟩
  have sub : e ⁻¹' U ⊆ root := by
    intro d hd
    apply apart _ _ _ _ g j ⟨w,k,le_rfl⟩ (lt'.trans_le o)
    rw [agree,agree]
    exact ⟨u hd,a hd⟩
  have back : Room θ bigger idx (available π r W) U p := by
    intro q e i B b
    obtain ⟨t,k,x,h,n,u,z⟩ := room q e i B b
    obtain ⟨v,l,a,c⟩ := (ok x t h).1
    obtain ⟨w,d,g⟩ := π.lift v t c
    exact ⟨t,k,x,⟨w,d.trans l,down _ _ _ d a,g⟩,n,u,z⟩
  obtain ⟨o,l,y⟩ := back.return_to A cl cc down
  exact ⟨o,l,U,sm,Subset.antisymm cover sub,y⟩

end Continuum.Preparation
end
