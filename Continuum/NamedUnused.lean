import Continuum.ShortTreeLift

/-! # Exact branch selection and preservation on every short named unused support -/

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

variable {X : Type} {idx : X → Index ρ} {W : X → P → Prop} {u : Set I}

local notation "π₂" => prior L C

def UnusedCC (L : I → Levels P θ ρ) (C : I → Value P) :=
  ∀ (S : I → Value (Sprout L C)) a, ShortSupport θ S a →
    (∀ b r, r ≤ a → (S b).atCond r → (C b)ᶜ.atCond r.first) →
    ∀ X : Index ρ → I → Node θ ρ → Value (Sprout L C),
      (∀ j b q, q ≤ a → (S b).atCond q → (⨆ v, X j b v).atCond q) →
      ∃ q ≤ a, ∃ j k, j < k ∧ ∀ b r, r ≤ q → (S b).atCond r →
        ∃ z ≤ r, ∃ v w, (X j b v).atCond z ∧ (X k b w).atCond z ∧
          Agree z (min v.1 w.1) (branchAt (moveTree (prior L C) (L b)) v)
            (branchAt (moveTree (prior L C) (L b)) w)

theorem unused_cc (s : Pools P θ τ ρ) (g : ∀ b, Tree (L b)) (cc : ProductCC L)
    (rd : ReadLists θ π₂) : UnusedCC L C := by
  intro S p m absent X tot
  obtain ⟨q,l,u,sz,sub⟩ := m.cover (rd.bound s.bounded)
  let Y (j : Index ρ) (b : u) v := X j b.val v ⊔ (S b.val)ᶜ
  have total (j b) : (⨆ v, Y j b v).atCond q := by
    apply (some_at ..).mpr
    intro r d
    obtain ⟨t,e,g|g⟩ := (S b.val).casesAt r
    · obtain ⟨z,k,v,w⟩ := (some_at ..).mp (tot j b.val t (e.trans (d.trans l)) g) t le_rfl
      exact ⟨z,k.trans e,v,left_at w⟩
    obtain ⟨i⟩ := Index.nonempty s.high.unct.le
    obtain ⟨k⟩ := Index.nonempty s.reg.aleph0_le
    exact ⟨t,e,(i,k),right_at g⟩
  obtain ⟨r,d,j,k,lt,v⟩ := spare s g cc rd sz Y total
  refine ⟨r,d.trans l,j,k,lt,?_⟩
  intro b z e m
  obtain ⟨t,h,x,y,w,f,o⟩ := v ⟨b,sub z (e.trans d) b m⟩ z e
    (absent b z (e.trans (d.trans l)) m)
  obtain ⟨a,f',m'|m'⟩ := w t le_rfl
  · obtain ⟨c,y',n|n⟩ := f a f'
    · exact ⟨c,y'.trans (f'.trans h),x,y,Value.down _ y' m',n,o.down (y'.trans f')⟩
    exact False.elim (n _ le_rfl (Value.down _ (y'.trans (f'.trans h)) m))
  exact False.elim (m' _ le_rfl (Value.down _ (f'.trans h) m))

theorem branch_iff (s : Pools P θ τ ρ) (g : ∀ b, Tree (L b)) (cc : ProductCC L)
    (rd : ReadLists θ π₂) (E : Node θ ρ ↪ Index ρ) (b : I) (a : Sprout L C) :
    Nonempty (Branch (bits E (moveTree (prior L C) (L b))) a) ↔ (C b).atCond a.first := by
  constructor
  · rintro ⟨h⟩
    apply Value.regular
    intro p l
    obtain ⟨q,d,m|m⟩ := (C b).casesAt p
    · exact ⟨q,d,m⟩
    have y := unused (a := a.move q (d.trans l)) s g cc rd m
    exact False.elim (y.no_path ((g b).short_lift rd) s.reg.aleph0_le s.high
      (x := h.path) (fun i => (h.cofinal i).down (a.move_le q (d.trans l))))
  exact fun m => ⟨selected g s.high s.reg.aleph0_le m E⟩



variable {m : ℕ}

theorem reads_at {L : I → Levels P (Batch.height m) (Batch.height (m+1))}
    (pool : ∀ j ≤ m, Pools P (Batch.height j) (width j) (Batch.height (j+1)))
    (g : ∀ b, Tree (L b)) (C : I → Value P) :
    ReadLists (Batch.height m) (prior L C) := by
  cases m with
  | zero => exact read_finite _
  | succ m =>
    exact read_lists (fuses g (height_reg _) (height_strict (Nat.lt_succ_self _))
      (infinite m) rfl (pool m (Nat.le_succ _)).collect)

theorem selection {L : I → Levels P (Batch.height m) (Batch.height (m+1))}
    (pool : ∀ j ≤ m, Pools P (Batch.height j) (width j) (Batch.height (j+1)))
    (g : ∀ b, Tree (L b)) (cc : ProductCC L) (C : I → Value P) :
    Function.Surjective (prior L C).proj ∧
    (prior L C).QuotientCC (Batch.height (m+1)) ∧
    ReadLists (Batch.height m) (prior L C) ∧ UnusedCC L C ∧
    (∀ b, Tree (moveTree (prior L C) (L b))) ∧
    ∀ b a, Nonempty (Branch (bits (Batch.labels m) (moveTree (prior L C) (L b))) a) ↔
      (C b).atCond a.first := by
  have s := pool m le_rfl
  have rd : ReadLists (Batch.height m) (prior L C) := reads_at pool g C
  exact ⟨onto s.reg.aleph0_le (s.le.trans_lt s.gap),quotient s g cc,rd,
    unused_cc s g cc rd,fun b => (g b).short_lift rd,branch_iff s g cc rd _⟩

end Sprout
end Continuum.Preparation.Batch.Grove
end
