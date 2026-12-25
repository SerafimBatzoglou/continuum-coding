import Continuum.FollowingTuples

/-! # At most one antichain index remains along each scheduled tuple -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


namespace Stage
variable {a c d : Stage P θ ρ I} {u : Set I} {τ : Cardinal.{0}}
local notation "G" => ranked P θ ρ I

variable {W : Index θ → Stage P θ ρ I → Lines P θ ρ u → Prop} {t : Index θ}

variable {H : Index θ → Trace a u}

variable {E : Index θ ≃ Tag θ}

variable {D : Index θ → u → Index θ → Value P}

variable {X : Lines P θ ρ u} {Y Z : Tuple P ρ u}
    {A : Index ρ → Stage P θ ρ I → Tuple P ρ u → Prop}

structure Decisions (a : Stage P θ ρ I) (A : Index ρ → Stage P θ ρ I → Tuple P ρ u → Prop) : Prop where
  dense : ∀ j c, c ≤ a → ∃ d ≤ c, ∃ Y, Present d Y ∧ A j d Y
  stable : ∀ j c d Y Z, d ≤ c → c ≤ a → A j c Y →
    (∀ b, Agree d.first c.height (Y b) (Z b)) → A j d Z
  unique : ∀ j k d Y, d ≤ a → Present d Y → A j d Y → A k d Y → j = k

def Seals (E : Index θ ≃ Tag θ) (D : Index θ → u → Index θ → Value P)
    (A : Index ρ → Stage P θ ρ I → Tuple P ρ u → Prop)
    (t : Index θ) (c : Stage P θ ρ I) (X : Lines P θ ρ u) (j : Index ρ) :=
  ∀ d ≤ c, ∀ Z, Present d Z → Along E D t c.height X d.first Z → ∀ k, A k d Z → j = k

def Handled (E : Index θ ≃ Tag θ) (D : Index θ → u → Index θ → Value P)
    (A : Index ρ → Stage P θ ρ I → Tuple P ρ u → Prop)
    (t : Index θ) (c : Stage P θ ρ I) (X : Lines P θ ρ u) :=
  ∃ j, Seals E D A t c X j

theorem Decisions.act (dec : Decisions a A) (s : Resources P θ ρ) (reg : RegularHeight ρ)
    (sub : u ⊆ a.support) (E : Index θ ≃ Tag θ) (fn : ∀ t p, FunctionAt (D t) p) :
    Acts a (Handled E D A) := by
  intro t c ca X v
  by_cases hit : ∃ d ≤ c, ∃ Y, Present d Y ∧ Along E D t c.height X d.first Y ∧ ∃ j, A j d Y
  · obtain ⟨d,l,Y,h,g,j,r⟩ := hit
    obtain ⟨L,w,f,y,b⟩ := g.follow (fn t _) v h s reg (sub.trans ca.supp) l
    refine ⟨d,l,L,w,f,⟨j,?_⟩,y⟩
    intro z k Z p e i m
    have da := l.trans ca
    exact dec.unique j i z Z (k.trans da) p
      (dec.stable j d z Y Z k da r (b.common e k.first (fn t _))) m
  obtain ⟨L,h,f,b⟩ := unchanged v t
  obtain ⟨j⟩ := Index.nonempty reg.unct.le
  refine ⟨c,le_rfl,L,h,f,⟨j,?_⟩,fun i l k => by rw [b i l k]; exact .refl _ _ _⟩
  intro d k Z p e i m
  apply False.elim
  apply hit
  refine ⟨d,k,Z,p,?_,i,m⟩
  intro a y q l g
  have z := e a y q l g
  rw [b a _ z.1]
  exact z



theorem schedule (s : Resources P θ ρ) (reg : θ.IsRegular) (sz : #u < θ)
    (E : Index θ ≃ Tag θ) :
    ∃ D : Index θ → u → Index θ → Value P, (∀ t p, FunctionAt (D t) p) ∧
      ∀ (B : u → Index θ → Value P) p, FunctionAt B p → ∃ q ≤ p, ∃ t,
        ∀ b k r, r ≤ q → (D t b k).atCond r → (E k).1 < t ∧ (B b k).atCond r := by
  obtain ⟨M,g,w⟩ := s.maps sz
  refine ⟨fun t => M (E t).1,fun _ => g _,?_⟩
  intro B p fn
  obtain ⟨q,k,i,v⟩ := w B p fn
  obtain ⟨r,d,S,h,z⟩ := Bounded.dense s.bounded (p := q) sz
    (F := fun b j x => (B b j).atCond x)
    (fun b x l => (some_at ..).mp (fn.total b) x (l.trans k))
    (fun _ _ _ _ l => Value.down _ l)
  obtain ⟨o,high⟩ := stage_bound reg h (fun j => (E j.val).1)
  have ex : ∃ j, o ≤ E.symm (i,j) := by
    by_contra! lt
    let e : Index θ → Iio o := fun j => ⟨_,lt j⟩
    have inj : Function.Injective e := fun _ _ a =>
      congrArg Prod.snd (E.symm.injective (congrArg Subtype.val a))
    exact (Index.small o).not_ge ((mk_ord_toType _).ge.trans (mk_le_of_injective inj))
  obtain ⟨j,l⟩ := ex
  refine ⟨r,d.trans k,E.symm (i,j),?_⟩
  intro b y x xr m
  simp only [E.apply_symm_apply] at m
  have a := (v b y x (xr.trans d)).mp m
  obtain ⟨q',e,c,n,t⟩ := z b x xr
  obtain rfl := fn.single q' (((e.trans xr).trans d).trans k) b c y t (Value.down _ e a)
  exact ⟨(high ⟨_,n⟩).trans_le l,a⟩

end Stage
end Continuum.Preparation.Batch.Grove
end
