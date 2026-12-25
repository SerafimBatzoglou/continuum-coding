import Continuum.LocalProjection

/-! # Transport the ordinal bound above any first condition fixing the induced labels -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

open BooleanTest Test
variable {B : Set Mu} {z w : V → Mu → Mu}

open Preparation Exclusion
variable {X Y : Type} [Preorder R] {π : Projection R P}
variable {L : LabelsAt P V}

namespace Whole

variable {T : Type} [Preorder T] {ν : Mu} {y : Bits (Whole L X Y)}
    {r : Whole L X Y} {s : Slice L p X Y}

def restrictEnum (a : Bits.Enumeration y (Projection.id _) r ν) (le : s.val ≤ r)
    {z : Bits T} {ρ : Projection (Slice L p X Y) T}
    (h : ∀ n t, y.bit n t.val ↔ z.bit n (ρ.proj t)) :
    Bits.Enumeration z ρ s ν where
  value x n t := a.value x n t.val
  stable _ _ _ _ e := a.stable _ _ _ _ e
  total u k x := by
    obtain ⟨t,d,n,m⟩ := a.total _ (show u.val ≤ r from le_trans k le) x
    exact ⟨⟨t,d.1.1.1.trans u.property⟩,d,n,m⟩
  inside u k x n m := (h _ u).mp (a.inside _ (le_trans k le) x n m)
  onto u k n m := by
    obtain ⟨v,l,x,g⟩ := a.onto _ (le_trans k le) n ((h _ u).mpr m)
    exact ⟨⟨v,l.1.1.1.trans u.property⟩,l,x,g⟩
  order u k x y m n hx hy :=
    (h _ u).symm.trans (a.order _ (le_trans k le) x y m n hx hy)

theorem common_slice {x : Fin 3 → Real (Whole L X Y)}
    {g : Fin 3 → Bits T} {ρ : Projection (Slice L p X Y) T}
    (lift : ∀ r t, t ≤ ρ.proj r → ∃ s ≤ r, ρ.proj s = t)
    (matchBits : ∀ i n u, (pack (x i)).bit n u.val ↔ (g i).bit n (ρ.proj u))
    (n : ℕ) (u : Slice L p X Y) :
    (bits (columns (x 0) (x 1) (x 2))).bit n u.val ↔
      (Bits.common (g 0) (g 1) (g 2)).bit n (ρ.proj u) := by
  rw [packed,← Bits.common_along _ _ _ ρ lift]
  constructor
  · intro h k t l
    obtain ⟨v,e,i,d,a,b,c⟩ := h k t.val l
    let s : Slice L p X Y := ⟨v,e.1.1.1.trans t.property⟩
    exact ⟨s,e,i,d,(matchBits _ _ s).mp a,(matchBits _ _ s).mp b,(matchBits _ _ s).mp c⟩
  · intro h k t l
    let s : Slice L p X Y := ⟨t,l.1.1.1.trans u.property⟩
    obtain ⟨v,e,i,d,a,b,c⟩ := h k s l
    exact ⟨v.val,e,i,d,(matchBits _ _ v).mpr a,(matchBits _ _ v).mpr b,(matchBits _ _ v).mpr c⟩

end Whole



variable {T : Type} [Preorder T] {r : R} {ν : Mu}

theorem local_codes {x y : Fin 3 → Real R}
    (eq : ∀ i, EqualReal π p (x i) (y i)) (l : π.proj r ≤ p)
    (code : CodesAt (columns (x 0) (x 1) (x 2)) ν r) :
    CodesAt (columns (y 0) (y 1) (y 2)) ν r := by
  have c (m : ℕ) (q : R) (k : q ≤ r) :
      (columns (y 0) (y 1) (y 2) m).atCond q ↔
      (columns (x 0) (x 1) (x 2) m).atCond q := by
    simp only [columns,all_at,some_at,inf_at]
    refine forall_congr' fun cut => forall_congr' fun a => imp_congr_right fun h =>
      exists_congr fun b => and_congr_right fun j => exists_congr fun t => ?_
    have d := (π.mono (j.trans (h.trans k))).trans l
    exact and_congr (eq 0 _ _ b d).symm
      (and_congr (eq 1 _ _ b d).symm (eq 2 _ _ b d).symm)
  obtain ⟨f,total,single,dom,order⟩ := code
  exact ⟨f,total,single,fun a q k => (c _ q k).trans (dom a q k),
    fun a b q k => (c _ q k).trans (order a b q k)⟩

theorem local_down {ρ : Projection T P} {F : Map T R} {y : ℕ → Value T}
    (fix : ∀ a, F (pull ρ (cone a)) = pull π (cone a))
    (l : π.proj r ≤ p) (code : CodesAt (F ∘ y) ν r) :
    ∃ t, Compatible (ρ.proj t) p ∧ Nonempty (Bits.Enumeration (bits y) (Projection.id _) t ν) := by
  obtain ⟨s,red⟩ := Map.reduction F r
  obtain ⟨e⟩ := enumerates code
  have m : (F (pull ρ (cone p))).atCond r := by
    rw [fix]
    exact fun _ k => ⟨_,le_rfl,k.trans l⟩
  obtain ⟨u,d,g⟩ := red _ m _ le_rfl
  exact ⟨s,⟨u,d,g⟩,⟨(Map.transport F s red e).descend (fun _ _ => Value.regular _)⟩⟩



open Whole

def commonBits (c : Numbering I V X Y) (u : Recipe c.Raw) (l : Set c.q.Triple → RealCode) :=
  let g (i : Fin 3) := Recipe.read (c.atPlace l i u)
  Bits.common (g 0) (g 1) (g 2)

theorem local_bound_at (c : Numbering I V X Y) (u : Recipe c.Raw) (l : Set c.q.Triple → RealCode)
    (L : LabelsAt P V) (π : Projection R P) {β : Mu}
    (bound : ∀ (T : Type) [Preorder T] (ρ : Projection T (c.Local l)) (t : T) (ν : Mu),
      Bits.Enumeration (commonBits c u l) ρ t ν → ν < β) :
    ∀ (p : P) (a : Fin 3 ↪ I),
      Frozen L p l (c.q.triple a) → ∀ (F : Map (Whole L X Y) R),
      (∀ s, F (pull (head L X Y) (cone s)) = pull π (cone s)) →
      ∀ (x : Fin 3 → Real R),
      (∀ i, EqualReal π p (x i) (Map.real F (readsRaw L (c.expand (fun _ => ∅) (a i) u)))) →
      ∀ r, π.proj r ≤ p → (low (columns (x 0) (x 1) (x 2)) β).atCond r := by
  let g (i : Fin 3) := Recipe.read (c.atPlace l i u)
  intro p a ok F fix x eq r k q d hit
  obtain ⟨v,j,ν,le,code⟩ := hit q le_rfl
  have e := (π.mono (j.trans d)).trans k
  let y (i : Fin 3) := readsRaw L (c.expand (fun _ => ∅) (a i) u)
  have h := local_codes (y := Map.real F ∘ y) eq e code
  simp only [Function.comp_apply,Map.columns_eq] at h
  obtain ⟨t,⟨b,m,n⟩,⟨enum⟩⟩ := local_down fix e h
  obtain ⟨s,sle,sb⟩ := (head L X Y).lift t b m
  let w : Slice L p X Y := ⟨s,sb.trans n⟩
  let ρ := project ok (c.a.triple a) (c.b.triple a)
  have matchBits (i j) (t : Slice L p X Y) :
      (pack (y i)).bit j t.val ↔ (g i).bit j (ρ.proj t) := by
    unfold y
    rw [← c.move_place _ l]
    exact bits_pushed ok _ _ _ _ _
  exact le.not_gt (bound _ ρ w ν
    (restrictEnum enum sle (common_slice (Whole.exact ok _ _) matchBits)))

/-- One ordinal works for every first condition freezing the same numbered
labels. The proposed ordinal isomorphism may be new in the final order. -/
theorem local_bound (c : Numbering I V X Y) (u : Recipe c.Raw) (l : Set c.q.Triple → RealCode)
    (L : LabelsAt P V) (π : Projection R P) :
    ∃ β : Mu, Labels.zero < β ∧ ∀ (p : P) (a : Fin 3 ↪ I),
      Frozen L p l (c.q.triple a) → ∀ (F : Map (Whole L X Y) R),
      (∀ s, F (pull (head L X Y) (cone s)) = pull π (cone s)) →
      ∀ (x : Fin 3 → Real R),
      (∀ i, EqualReal π p (x i) (Map.real F (readsRaw L (c.expand (fun _ => ∅) (a i) u)))) →
      ∀ r, π.proj r ≤ p → (low (columns (x 0) (x 1) (x 2)) β).atCond r := by
  let g (i : Fin 3) := Recipe.read (c.atPlace l i u)
  obtain ⟨β,pos,bound⟩ := Bits.uniform_bound (Bits.common (g 0) (g 1) (g 2))
  refine ⟨β,pos,?_⟩
  exact local_bound_at c u l L π bound

end Continuum.Iteration.Prescribe
end
