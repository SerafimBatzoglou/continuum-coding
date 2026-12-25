import Continuum.FlexibleRoot

/-! # Choosing the second reading level under the first-stage decisions -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

open BooleanTest Test
variable {B : Set Mu} {z w : V → Mu → Mu}

open Preparation Exclusion
variable {X Y : Type} [Preorder R] {π : Projection R P}
variable {L : LabelsAt P V}

variable (E : LocalLevels B X Y R)
open Tags

theorem cone_below {u v : P} (l : u ≤ v) : cone u ≤ cone v :=
  le_cone.mpr fun _ d => ⟨_,le_rfl,d.trans l⟩

theorem over_first (π : Projection R P) (r : R) (p : P) (l : π.proj r ≤ p) :
    cone r ≤ pull π (cone p) :=
  le_cone.mpr fun _ d => ⟨_,le_rfl,d.trans l⟩

theorem LocalLevels.condition (r : R) :
    ∃ t : Mu, ∀ i ≥ t, ∃ q : StageLevel B X Y, q.1.1.first ≤ E.π.proj r ∧
      E.levels.read i (cone q) ≤ cone r := by
  obtain ⟨t,h⟩ := E.levels.eventual r
  refine ⟨t,?_⟩
  intro i it
  obtain ⟨b,hb⟩ := h i it
  obtain ⟨q,hq⟩ := Map.reduction (E.levels.read i) r
  have d := hq b (by rw [hb]; exact le_cone.mp le_rfl)
  let σ := Whole.head (splitLabels (tag B)) X Y
  have m := hq (pull σ (cone (E.π.proj r))) (by
    rw [E.fixes]
    exact le_cone.mp (over_first E.π r _ le_rfl))
  obtain ⟨a,k,g⟩ := m _ le_rfl
  obtain ⟨s,l,w⟩ := σ.lift q a k
  exact ⟨s,w.trans g,(OrderHomClass.mono (E.levels.read i)
    (le_cone.mpr (b.down l d))).trans_eq hb⟩

theorem LocalLevels.color (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) {r : R}
    (f : I ↪ Kappa) (q : I → A.SplitOrder B)
    (large : ℵ₁ < #{i | Compatible (E.π.proj r) (q i)})
    (c : Kappa → Mu → Value R) (full : ∀ i, (⨆ v, c i v).atCond r) :
    ∃ (J : Type) (g : J ↪ I) (η v : Mu) (s : J → StageLevel B X Y)
      (base : Raw (A.VertexSet B) X Y),
      ℵ₁ < #J ∧ Whole.uniform (Whole.flat ∘ s) base ∧
      (∀ i, (s i).1.1.first ≤ q (g i)) ∧
      (∀ i, (s i).1.1.first ≤ E.π.proj r) ∧
      ∀ i, E.levels.read η (cone (s i)) ≤ cone r ⊓ c (f (g i)) v := by
  let D := {i | Compatible (E.π.proj r) (q i)}
  have dec (i : D) : ∃ w ≤ r, E.π.proj w ≤ q i.val ∧ ∃ v, (c (f i.val) v).atCond w := by
    obtain ⟨a,l,h⟩ := i.property
    obtain ⟨u,k,m⟩ := E.π.lift r a l
    obtain ⟨w,d,v,e⟩ := (some_at ..).mp (full (f i.val)) u k
    exact ⟨w,d.trans k,(E.π.mono d).trans (m.trans h),v,e⟩
  choose w le h v e using dec
  choose δ good using fun i => E.condition (w i)
  obtain ⟨J,g,η,bj,same⟩ := Levels.thin large δ
  obtain ⟨K,b,u,bk,same'⟩ := Levels.thin bj (v ∘ g)
  let a := b.trans g
  choose s m hz using fun i => good (a i) η (same _).le
  obtain ⟨U,t,base,bu,fr⟩ := Whole.uniformize ch bk (Whole.flat ∘ s)
  refine ⟨U,(t.trans a).trans (Function.Embedding.subtype _),η,u,s ∘ t,base,bu,fr,
    fun i => (m _).trans (h _),fun i => (m _).trans (E.π.mono (le _)),?_⟩
  intro i
  have eq : v (a (t i)) = u := same' (t i)
  rw [← eq]
  exact (hz (t i)).trans (le_inf (cone_below (le _)) (le_cone.mpr (e _)))



theorem LocalLevels.useRows {j : Mu} {r : R} {η v : Mu}
    {c : Kappa → Mu → Value R} {edge : Kappa → Kappa → Kappa → Value R}
    {s : I → StageLevel B X Y} {base : Raw (A.VertexSet B) X Y}
    (f : I ↪ Kappa) (u : Whole.uniform (Whole.flat ∘ s) base)
    (dec : ∀ i, E.levels.read η (cone (s i)) ≤ cone r ⊓ c (f i) v)
    (g : (Slot j × ℕ) ↪ I) (t : A.SplitOrder B)
    (below : ∀ a, t ≤ (s (g a)).1.1.first)
    (under : t ≤ E.π.proj r)
    (cross : ∀ x y z, Presentation.K (rep j) x y z → ∀ m n k, ∀ w, E.π.proj w ≤ t →
      (edge (f (g (x,m))) (f (g (y,n))) (f (g (z,k)))).atCond w) :
    ∃ w ≤ r, CopyAt (Presentation.K (rep j)) edge c w := by
  let G := g.trans f
  let H : Triples (Slot j × ℕ) := fun a b d =>
    ∀ w, E.π.proj w ≤ t → (edge (G a) (G b) (G d)).atCond w
  let q (a) := Whole.atBase (splitLabels (tag B)) t (Whole.flat (s (g a)))
  let F := E.levels.read η
  obtain ⟨sch⟩ := Whole.schedule (edge := H) u (splitLabels (tag B)) t g (v,η) cross
  have read (a) : F (cone (q a)) ≤ cone r ⊓ c (G a) v := by
    have le : q a ≤ s (g a) := Whole.below (below a) le_rfl
    exact (OrderHomClass.mono F (cone_below le)).trans (dec _)
  let a := sch.Y (Hub.c,0)
  obtain ⟨w,hit⟩ := E.realize η (q a) r under
  obtain ⟨d,k,l⟩ := (read a w hit).1 w le_rfl
  have m : F (cone (q a)) ≤ pull E.π (cone t) := by
    rw [← E.fixes η]
    exact OrderHomClass.mono F (over_first (Whole.head _ _ _) _ _ le_rfl)
  obtain ⟨p,b,h⟩ := m w hit _ (E.π.mono k)
  obtain ⟨y,yd,yp⟩ := E.π.lift d p b
  have onBase : (F (cone sch.base)).atCond y := by
    have lt : q a ≤ sch.base := sch.below _ _
    exact (OrderHomClass.mono F (cone_below lt)) y (Value.down _ (yd.trans k) hit)
  refine ⟨y,yd.trans l,CopyAt.embed G ?_⟩
  exact mapped_below F sch onBase (fun i => (read i).trans inf_le_right)
    (fun _ _ _ hc => hc y (yp.trans h))

end Continuum.Iteration.Prescribe
end
