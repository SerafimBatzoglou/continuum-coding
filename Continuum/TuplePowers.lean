import Continuum.HeightOperations

/-! # The box of tuples below a proposed maximum -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
open Tuple Packing
variable {ρ : Cardinal.{0}} {X : Type} {h : ρ ≤ base (m+1)} {A : Block ρ X}
    {t : Scheme h A} {f : Γ → X} {g : Γ → Continuum.Index ρ}

def Expressed (P : Type) [Preorder P] [Nonempty P] (R : BRel m) :=
  ∃ r : Binary P, Reads R r

namespace Expressed
variable {R S : BRel m}

theorem lt : Expressed P (BRel.lt (height := m)) := ⟨_,Reads.lt⟩
theorem eq : Expressed P (BRel.eq (height := m)) := ⟨_,Reads.eq⟩
theorem neg (s : Expressed P R) : Expressed P R.neg :=
  s.elim fun _ r => ⟨_,r.neg⟩
theorem flip (s : Expressed P R) : Expressed P R.flip :=
  s.elim fun _ r => ⟨_,r.flip⟩
theorem left (s : Expressed P R) : Expressed P R.left :=
  s.elim fun _ r => ⟨_,r.proj false⟩
theorem right (s : Expressed P R) : Expressed P R.right :=
  s.elim fun _ r => ⟨_,r.proj true⟩
theorem fst (s : Expressed P R) : Expressed P R.fst := s.flip.left.flip
theorem snd (s : Expressed P R) : Expressed P R.snd := s.flip.right.flip
theorem and (s : Expressed P R) (u : Expressed P S) : Expressed P (R.and S) :=
  s.elim fun _ r => u.elim fun _ t => ⟨_,r.and t⟩
theorem or (s : Expressed P R) (u : Expressed P S) : Expressed P (R.or S) :=
  s.elim fun _ r => u.elim fun _ t => ⟨_,r.or t⟩
theorem lex (s : Expressed P R) (u : Expressed P S) : Expressed P (R.lex S) :=
  s.left.fst.or (eq.left.fst.and u.right.snd)
end Expressed

structure Box (P : Type) [Preorder P] [Nonempty P] (t : Scheme h A) : Prop where
  power : ∀ {Γ : Type 1} {C : Context m Γ} {v : C.Slot → Obj P} {p : P}
    {g : Γ → Continuum.Index ρ} {u : C.Term (fun γ => val h (g γ))} {i : Continuum.Index ρ},
    Computes u v (liftV P (val h i)) p → Computes (t.power g u) v (liftV P (t.box i)) p
  lex : Expressed P t.lex
  left : Expressed P t.left
  right : Expressed P t.right
  both : Expressed P t.both

theorem Box.atom (h : ρ ≤ base (m+1)) (inf : ℵ₀ ≤ ρ) : Box P (Tuple.atom h inf) := by
  refine ⟨?_,Expressed.lt,Expressed.lt,Expressed.lt,Expressed.lt⟩
  intro Γ C v p g u i r
  have g' := r.replace (Packed.ground_packed (aleph0_le_aleph _) _ (sizeOfRank h i))
    (liftV_ord _ (sizeOfRank h i) p)
  apply Computes.replace _ (liftV_packed _) (eq_flip (liftV_ord _ (Tuple.succSmall h i) p))
  exact g'.successor (Tuple.succSmall h i) (fun _ _ => Context.Term.ord_succ _)

theorem cube_product (t : Scheme h A) (i : Continuum.Index ρ) :
    Context.Term.Product (Tuple.closed h i) (t.box i) (t.cons.box i) := by
  constructor
  · intro z a
    obtain ⟨⟨x,y⟩,le,rfl⟩ := (t.cons.member _ _).mp a
    exact ⟨_,(closed_mem h _ _).mpr ⟨x,(max_le_iff.mp le).1,rfl⟩,
      _,(t.member _ _).mpr ⟨y,(max_le_iff.mp le).2,rfl⟩,rfl⟩
  · intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := (closed_mem h _ _).mp hx
    obtain ⟨w,hw,rfl⟩ := (t.member _ _).mp hy
    exact ⟨_,(t.cons.member _ _).mpr ⟨(u,w),max_le hu hw,rfl⟩,rfl⟩

theorem Box.cons (r : Box P t) : Box P t.cons := by
  refine ⟨?_,Expressed.lt.lex r.lex,Expressed.lt.left.and r.left.right,
    Expressed.lt.fst.or r.right.snd,
    (Expressed.lt.left.fst.or r.right.left.snd).and
      (r.left.right.fst.or r.both.right.snd)⟩
  intro Γ C v p g u i s
  exact Computes.two (product_realizes P)
    (fun γ => (product_realizes P).ground_unique (cube_product t (g γ)))
    ((Box.atom h A.inf).power s) (r.power s) (cube_product t i)

end Continuum.FiniteHeight.Values
end
