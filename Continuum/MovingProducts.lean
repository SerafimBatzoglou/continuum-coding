import Continuum.FrontReadings

/-! # Short products on arbitrary named subsets of the forest -/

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

variable {L : I → Levels P θ ρ} {X Y : u → Node θ ρ → Value P}

variable {S : I → Value P}

def ShortSupport (θ : Cardinal.{0}) (S : I → Value P) (p : P) :=
  ∃ (J : Type), #J < θ ∧ ∃ F : J → I → Value P,
    (∀ q ≤ p, ∀ j b c, (F j b).atCond q → (F j c).atCond q → b = c) ∧
    ∀ q ≤ p, ∀ b, (S b).atCond q → (⨆ j, F j b).atCond q

theorem ShortSupport.cover (m : ShortSupport θ S p) (bd : Bounded θ P) :
    ∃ q ≤ p, ∃ u : Set I, #u < θ ∧ ∀ r ≤ q, ∀ b, (S b).atCond r → b ∈ u := by
  obtain ⟨J,h,F,f,w⟩ := m
  let D j b := cone p ⊓ F j b
  have one (j b c r) (t : (D j b).atCond r) (e : (D j c).atCond r) : b = c := by
    obtain ⟨z,l,d⟩ := t.1 r le_rfl
    exact f z d j b c (Value.down _ l t.2) (Value.down _ l e.2)
  obtain ⟨q,l,u,sz,g⟩ := bd h D one p
  refine ⟨q,l,u,sz,?_⟩
  intro r d b v
  obtain ⟨z,k,j,e⟩ := (some_at ..).mp (w r (d.trans l) b v) r le_rfl
  exact g z (k.trans d) j b ⟨fun _ y => ⟨_,le_rfl,y.trans (k.trans (d.trans l))⟩,e⟩

def NamedCC (L : I → Levels P θ ρ) :=
  ∀ (S : I → Value P) p, ShortSupport θ S p →
    ∀ X : Index ρ → I → Node θ ρ → Value P,
      (∀ j b q, q ≤ p → (S b).atCond q → (⨆ v, X j b v).atCond q) →
      ∃ q ≤ p, ∃ j k, j < k ∧ ∀ b r, r ≤ q → (S b).atCond r →
        ∃ z ≤ r, ∃ v w, (X j b v).atCond z ∧ (X k b w).atCond z ∧
          Agree z (min v.1 w.1) (branchAt (L b) v) (branchAt (L b) w)

theorem ProductCC.named (cc : ProductCC L) (bd : Bounded θ P) (inf : ℵ₀ ≤ θ) (gap : θ < ρ) :
    NamedCC L := by
  intro S p m X tot
  obtain ⟨q,l,u,sz,sub⟩ := m.cover bd
  let Y (j : Index ρ) (b : u) v := X j b.val v ⊔ (S b.val)ᶜ
  have total (j b) : (⨆ v, Y j b v).atCond q := by
    apply (some_at ..).mpr
    intro r d
    obtain ⟨t,e,g|g⟩ := (S b.val).casesAt r
    · obtain ⟨z,k,v,w⟩ := (some_at ..).mp (tot j b.val t (e.trans (d.trans l)) g) t le_rfl
      exact ⟨z,k.trans e,v,left_at w⟩
    obtain ⟨i⟩ := Index.nonempty (inf.trans gap.le)
    obtain ⟨k⟩ := Index.nonempty inf
    exact ⟨t,e,(i,k),right_at g⟩
  obtain ⟨r,d,j,k,lt,v⟩ := cc u sz Y q total
  refine ⟨r,d.trans l,j,k,lt,?_⟩
  intro b z e s
  obtain ⟨t,h,x,y,w,g,o⟩ := v ⟨b,sub z (e.trans d) b s⟩ z e
  obtain ⟨a,f,m|m⟩ := w t le_rfl
  · obtain ⟨c,y',n|n⟩ := g a f
    · exact ⟨c,y'.trans (f.trans h),x,y,Value.down _ y' m,n,o.down (y'.trans f)⟩
    exact False.elim (n _ le_rfl (Value.down _ (y'.trans (f.trans h)) s))
  exact False.elim (m _ le_rfl (Value.down _ (f.trans h) s))



theorem adjusted_products {n m : ℕ} (it : Iterated n P) (l : m ≤ n) {I : Type}
    {L : I → Levels (Stage P (height m) (height (m+1)) I) (height m) (height (m+1))}
    (disp : ∀ b, Stage.Displays b (L b))
    {G : Ranked R (Stage P (height m) (height (m+1)) I) (height (m+1))}
    (f : G.Fuses (width m)) :
    ProductCC (fun b => moveTree G.toProjection (L b)) ∧
    NamedCC (fun b => moveTree G.toProjection (L b)) ∧ Bounded (height m) R := by
  have s := adjusted it l
  have g := Stage.adjusted_fusion (I := I) it l
  have reg : (height m).IsRegular := by
    cases m
    · exact isRegular_aleph0
    exact (height_reg _).reg
  have gap := height_strict (Nat.lt_succ_self m)
  have cc := (Stage.full_cc s g reg gap disp).lift gap f
  have bd : Bounded (height m) R := by
    cases m with
    | zero => exact finite_bounded
    | succ m =>
      have h := (increasing (Nat.lt_succ_self m)).le
      intro A B
      exact bound_succ (infinite m) (f.collect h (g.collect h (it.collect m)))
  exact ⟨cc,cc.named bd s.inf gap,bd⟩

end Continuum.Preparation.Batch.Grove
end
