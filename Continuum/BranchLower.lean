import Continuum.BranchConditions

/-! # Lower bounds for compatible named conditions in the branch product -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


variable {L : I → Levels P θ ρ} {C : I → Value P} {b : I} {τ : Cardinal.{0}}

namespace Sprout
variable {a c d : Sprout L C} {U : Set (Sprout L C)}

def Aligned (p : P) (U : Set (Sprout L C)) :=
  ∀ a ∈ U, ∀ c ∈ U, ∀ q ≤ p, q ≤ a.first → q ≤ c.first → ∀ b ∈ a.support ∩ c.support,
    (C b).atCond q → Agree q (min a.height c.height) (a.top b) (c.top b)

theorem Aligned.lower (ok : Aligned p U) (g : ∀ b, Tree (L b)) (reg : RegularHeight ρ)
    (small : #U < θ) (rank : Index θ) (h : Index ρ) (tall : ∀ x ∈ U, x.height ≤ h)
    (sz : #(⋃ x : U, x.val.support) < θ) :
    ∃ z : Sprout L C, z.first = p ∧ z.rank = rank ∧ ∀ a ∈ U, a.rank ≤ rank →
      ∀ y ≤ z, y.first ≤ a.first → y ≤ a := by
  let A (b : I) i x q := q ≤ p ∧ (C b).atCond q ∧ ∃ a ∈ U, b ∈ a.support ∧
    q ≤ a.first ∧ a.height = i ∧ a.top b = x
  have v (b) : Prefixes p h (L b h) (A b) := by
    refine ⟨?_,?_,?_,?_⟩
    · rintro i x q r l ⟨d,n,a,m,k,t,u⟩
      exact ⟨l.trans d,Value.down _ l n,a,m,k,l.trans t,u⟩
    · rintro i x q ⟨_,_,a,m,_,_,rfl,_⟩
      exact tall a m
    · rintro q _ i x ⟨_,_,a,m,k,t,rfl,rfl⟩
      exact ((g b).same q _ _ (tall a m) q le_rfl _).mp ((a.valid b k).down t)
    rintro q d i j x y ⟨_,n,a,m,k,t,rfl,rfl⟩ ⟨_,_,c,e,f,u,rfl,rfl⟩
    exact ok a m c e q d t u b ⟨k,f⟩ n
  have few (b) : Few p θ (fun i q => ∃ x, A b i x q) := by
    intro q _
    refine ⟨q,le_rfl,height '' U,mk_image_le.trans_lt small,?_⟩
    rintro r _ _ ⟨_,_,_,a,m,_,_,rfl,_⟩
    exact mem_image_of_mem _ m
  choose Z good same using fun b => (v b).extend ((g b).good p h) reg (few b)
  let z : Sprout L C := ⟨p,rank,h,_,sz,Z,fun b _ => good b⟩
  refine ⟨z,rfl,rfl,?_⟩
  intro a m le y l d
  have sub : a.support ⊆ z.support := fun _ n => mem_iUnion.mpr ⟨⟨a,m⟩,n⟩
  refine ⟨d,le.trans l.rank,(tall _ m).trans l.height,sub.trans l.sub,?_⟩
  intro b k q u n
  exact (same b q (u.trans l.first) _ _ ⟨u.trans l.first,n,a,m,k,u.trans d,rfl,rfl⟩).trans
    ((l.same b (sub k) q u n).cut (tall a m))

theorem coherent_aligned (co : (ranked L C).Coherent U) (p : P) : Aligned p U := by
  intro a m c n q _ d e b k l
  rcases le_total a.rank c.rank with r|r
  · have f : c.move q e ≤ a := co a m c n r _ (c.move_le q e) d
    exact (f.same b k.1 q le_rfl l).cut (min_le_left _ _)
  have f : a.move q d ≤ c := co c n a m r _ (a.move_le q d) e
  exact (f.same b k.2 q le_rfl l).symm.cut (min_le_right _ _)

theorem fuses (g : ∀ b, Tree (L b)) (reg : RegularHeight ρ) (gap : θ < ρ)
    (inf : ℵ₀ ≤ τ) (succ : θ = Order.succ τ) (coll : CollectsAt τ P) :
    (ranked L C).Fuses τ := by
  have low : RegularHeight θ := by
    rw [succ]
    exact ⟨isRegular_succ inf,inf.trans_lt (Order.lt_succ _)⟩
  refine ⟨inf,succ,coll,?_⟩
  intro S co small a m p d
  obtain ⟨h,t⟩ := reg.strict_bound (small.trans gap) (fun x => x.val.height)
  obtain ⟨r,f⟩ := low.strict_bound small (fun x => x.val.rank)
  have sz : #(⋃ x : S, x.val.support) < θ :=
    (card_iUnion_lt_iff_forall_of_isRegular low.reg small).mpr (fun x => x.val.small)
  obtain ⟨y,k,e,w⟩ := (coherent_aligned co p).lower g reg small r h
    (fun x n => (t ⟨x,n⟩).le) sz
  exact ⟨y,k.le,fun x n _ => ⟨(f ⟨x,n⟩).trans_eq e.symm,w x n (f ⟨x,n⟩).le⟩⟩



theorem merge (g : ∀ b, Tree (L b)) (reg : RegularHeight ρ) (inf : ℵ₀ ≤ θ)
    (l : p ≤ a.first) (k : p ≤ c.first)
    (ok : ∀ b ∈ a.support ∩ c.support, ∀ q ≤ p, (C b).atCond q →
      Agree q (min a.height c.height) (a.top b) (c.top b)) :
    ∃ d ≤ a, d ≤ c ∧ d.first = p := by
  let S : Set (Sprout L C) := {a,c}
  have small : #S < θ := (lt_aleph0_iff_set_finite.mpr
    ((finite_singleton c).insert a)).trans_le inf
  have sz : #(⋃ x : S, x.val.support) < θ := by
    have sub : (⋃ x : S, x.val.support) ⊆ a.support ∪ c.support := by
      intro b m
      obtain ⟨⟨x,e⟩,v⟩ := mem_iUnion.mp m
      rcases e with rfl|h
      · exact Or.inl v
      obtain rfl := show x = c from h
      exact Or.inr v
    exact ((mk_le_mk_of_subset sub).trans (mk_union_le _ _)).trans_lt
      (add_lt_of_lt inf a.small c.small)
  have al : Aligned p S := by
    simp only [Aligned,S,mem_insert_iff,mem_singleton_iff]
    rintro _ (rfl|rfl) _ (rfl|rfl) q d _ _ b u v
    · exact .refl _ _ _
    · exact ok b u q d v
    · rw [min_comm]
      exact (ok b ⟨u.2,u.1⟩ q d v).symm
    exact .refl _ _ _
  obtain ⟨z,e,f,y⟩ := al.lower g reg small (max a.rank c.rank) (max a.height c.height)
    (by
      simp only [S,mem_insert_iff,mem_singleton_iff]
      rintro _ (rfl|rfl)
      · exact le_max_left _ _
      exact le_max_right _ _) sz
  exact ⟨z,y a (Or.inl rfl) (le_max_left _ _) _ le_rfl (e.le.trans l),
    y c (Or.inr rfl) (le_max_right _ _) _ le_rfl (e.le.trans k),e⟩

end Sprout
end Continuum.Preparation.Batch.Grove
end
