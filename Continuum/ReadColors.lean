import Continuum.AdjustedCopies

/-! # Reading the color choices at a second level and embedding the resulting copy -/

noncomputable section
namespace Continuum.Preparation.Batch.Arrays
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Prescribe SmallName Test
open BooleanTest.Game (left_at right_at pick_at)
variable {P R V I J X Y : Type} [Preorder P] [Preorder R] {p q : P}
    {ρ : Projection R P} {m : ℕ} {L : LabelsAt P V}

open Exclusion

open Function Sealing
variable {s : I → Set V} {idx : I → Domain} {a : I → P} {root : Set V}

open Iteration.Prescribe.Whole
open Continuum.Preparation.Colors (Slots support finite Trace trace small uniform left_pre right_pre)
variable {S : Type} {y : I → Set S} {o : Set S}

open Tags Presentation
variable {B : Type} [Countable B] {j : Mu}

variable {M : LabelsAt P Vertices} {E : Levels (Whole M X Y) R}

theorem read_condition (fix : FixedHead ρ (onAll E)) (r : R) :
    ∃ i, ∃ q : Whole M X Y, q.1.1.first ≤ ρ.proj r ∧ E.read i (cone q) ≤ cone r := by
  obtain ⟨i,h⟩ := E.eventual r
  obtain ⟨b,hb⟩ := h i le_rfl
  obtain ⟨q,hq⟩ := Map.reduction (E.read i) r
  have d := hq b (by rw [hb]; exact le_cone.mp le_rfl)
  let σ := Whole.head M X Y
  have e : E.read i (pull σ (cone (ρ.proj r))) = pull ρ (cone (ρ.proj r)) := fix i _
  have m := hq (pull σ (cone (ρ.proj r))) (by
    rw [e]
    exact le_cone.mp (over_first ρ r _ le_rfl))
  obtain ⟨a,k,g⟩ := m _ le_rfl
  obtain ⟨s,l,w⟩ := σ.lift q a k
  exact ⟨i,s,w.trans g,(OrderHomClass.mono (E.read i)
    (le_cone.mpr (b.down l d))).trans_eq hb⟩

theorem color_decisions (h : Rich y idx a o p) (A : Wide P)
    (fix : FixedHead ρ (onAll E)) {r : R} (l : ρ.proj r ≤ p)
    (c : Domain → Mu → Value R) (total : ∀ i, (⨆ v, c i v).atCond r) :
    ∃ (J : Type) (g : J → I) (b : J → P) (q : P) (η v : Mu) (u : J → Raw Vertices X Y),
      Rich (y ∘ g) (idx ∘ g) b o q ∧
      ∀ i, b i ≤ a (g i) ∧ b i ≤ ρ.proj r ∧
        E.read η (cone (atBase M (b i) (u i))) ≤ cone r ⊓ c (idx (g i)) v := by
  let D (i : I) (w : Whole M X Y) (t : Mu × Mu) := w.1.1.first ≤ a i ∧
    w.1.1.first ≤ ρ.proj r ∧ E.read t.1 (cone w) ≤ cone r ⊓ c (idx i) t.2
  let Z := {z : I × Whole M X Y × (Mu × Mu) // D z.1 z.2.1 z.2.2}
  let f := fun x : Z => x.val.1
  let s := fun x : Z => x.val.2.1
  have plenty : Rich (y ∘ f) (idx ∘ f) (fun i => (s i).1.1.first) o (ρ.proj r) := by
    intro q k j U z
    obtain ⟨t,d,i,e,v,x,w⟩ := h _ (k.trans l) j U z
    obtain ⟨b,m,n⟩ := ρ.lift _ _ (d.trans k)
    obtain ⟨a,g,v',u⟩ := (some_at ..).mp (total (idx i)) b m
    obtain ⟨η,o,b',l'⟩ := read_condition fix a
    have j' := b'.trans ((ρ.mono g).trans n)
    have bit := l'.trans (le_inf (cone_below (g.trans m)) (le_cone.mpr u))
    exact ⟨_,j'.trans d,⟨(i,o,η,v'),j'.trans e,j'.trans (d.trans k),bit⟩,le_rfl,v,x,w⟩
  have size : #(Mu × Mu) ≤ ℵ₁ := by
    rw [mk_prod,lift_id,show #Mu = ℵ₁ from mk_ord_toType _,mul_eq_self aleph0_lt_aleph_one.le]
  obtain ⟨q,_,J,e,t,m,k⟩ := plenty.chooseKey A (fun i => i.val.2.2) (size.trans ((mk_ord_toType _).symm.le.trans mu_le))
  refine ⟨J,f ∘ e,fun i => (s (e i)).1.1.first,q,t.1,t.2,flat ∘ s ∘ e,m,?_⟩
  intro i
  have eq : (e i).val.2.2 = t := (k i).1
  rw [← eq]
  exact (e i).property



theorem copy (fix : FixedHead ρ (onAll E)) {r : R} {η v : Mu}
    {c : Domain → Mu → Value R} {edge : Domain → Domain → Domain → Value R}
    {u : Slots j → Raw Vertices X Y} {base : Raw Vertices X Y}
    (f : Slots j ↪ Domain) (unif : Whole.uniform u base) (t : P)
    (dec : ∀ i, E.read η (cone (atBase M t (u i))) ≤ cone r ⊓ c (f i) v)
    (cross : ∀ x y z, Presentation.K (rep j) x y z → ∀ m n k, ∀ w, ρ.proj w ≤ t →
      (edge (f (x,m)) (f (y,n)) (f (z,k))).atCond w) :
    ∃ w ≤ r, CopyAt (Presentation.K (rep j)) edge c w := by
  let H : Triples (Slots j) := fun a b d =>
    ∀ w, ρ.proj w ≤ t → (edge (f a) (f b) (f d)).atCond w
  let F := E.read η
  obtain ⟨sch⟩ := Whole.schedule (edge := H) unif M t (Embedding.refl _) (v,η) cross
  let a := sch.Y (Hub.c,0)
  obtain ⟨w,hit⟩ := E.realize η (atBase M t (u a))
  obtain ⟨d,k,l⟩ := (dec a w hit).1 w le_rfl
  have e : F (pull (head M X Y) (cone t)) = pull ρ (cone t) := fix η t
  have m : F (cone (atBase M t (u a))) ≤ pull ρ (cone t) := by
    rw [← e]
    exact OrderHomClass.mono F (over_first (Whole.head _ _ _) _ _ le_rfl)
  obtain ⟨p,b,h⟩ := m w hit _ (ρ.mono k)
  obtain ⟨y,yd,yp⟩ := ρ.lift d p b
  have onBase : (F (cone sch.base)).atCond y := by
    have lt : atBase M t (u a) ≤ sch.base := sch.below _ _
    exact (OrderHomClass.mono F (cone_below lt)) y (Value.down _ (yd.trans k) hit)
  refine ⟨y,yd.trans l,embedCopy f ?_⟩
  exact mapped_below F sch onBase (fun i => (dec i).trans inf_le_right)
    (fun _ _ _ hc => hc y (yp.trans h))

end Continuum.Preparation.Batch.Arrays
end
