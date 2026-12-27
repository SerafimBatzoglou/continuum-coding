import OmegaAD.FrameProof

noncomputable section
namespace OmegaAD.Tree
open Continuum Value Forcing Logic Pattern StationaryName Cardinal Preparation
variable {P : Type} [Preorder P] {p : P} {e : Table} {T : I → Ground} {f : Paint}
    {n : ℕ} {v : Vec I n}

def origin (T : I → Ground) [NeZero n] (m : StrictMono v) : Roots T where
  X := Fin n
  small := inferInstance
  live := inferInstance
  tree := v
  height := nat 0
  root := fun _ => 0
  legal := fun _ _ => rfl
  distinct := fun _ _ h => m.injective (Prod.mk.inj h).1

theorem root_below {a : I} {x : ℕ} (R : Ground) (h : nat 0 < a) (l : Label a x) :
    R.below (nat 0) 0 a x := by
  obtain ⟨j,k⟩ := R.project h l
  obtain rfl := (R.typed k).2.1 rfl
  exact k

theorem ground_level {a b : I} {x y : Vec ℕ n} :
    (level (fun i => (T i).name P) v a x b y).atCond p ↔
      ∀ j, (T (v j)).below a (x j) b (y j) := all_at ..

theorem Protected.survive (r : Protected e T P) : Survive e T P := by
  intro n pos _ v m good
  let _ : NeZero n := ⟨Nat.ne_of_gt pos⟩
  let D := origin T m
  have g : source e D.support := good
  apply Value.ext
  intro p
  refine iff_of_true (of_meet ?_) True.intro
  intro pol q _ A d leg high
  let B (a : I) (x : Vec ℕ n) (q : P) := nat 0 < a ∧ A a x q
  have hb : High B q := by
    intro s k i
    obtain ⟨u,t,a,ia,x,h⟩ := high s k i
    exact ⟨u,t,a,ia,x,(Pattern.zero_le _).trans_lt ia,h⟩
  obtain ⟨z,l,a,b,ab,x,y,⟨_,hx⟩,⟨_,hy⟩,u⟩ :=
    r D g pol q B (fun _ _ _ _ k h => ⟨h.1,d k h.2⟩)
      (fun _ _ _ h j => root_below _ h.1 (leg _ _ _ h.2 j)) hb
  refine ⟨z,l,a,b,ab,x,y,hx,hy,?_⟩
  cases pol
  · exact fun _ _ h => Bool.false_ne_true (u.mp (ground_level.mp h))
  · exact ground_level.mpr (u.mpr rfl)

theorem rigid (cp : ClosurePoints ℵ₁ P) (r : Protected e T P)
    (paint : Paints e T f) (pr : Primal e T P) :
    Comparison (valid (P := P) tests) e := compare cp r paint pr r.survive

theorem conclusion [Nonempty P] (cp : ClosurePoints ℵ₁ P) (r : Protected e T P)
    (paint : Paints e T f) (pr : Primal e T P)
    (u : e.Single) (all : ∀ z, e.Covers z) (g : Diamond e.guess)
    (cc : ChainCondition (Order.succ ℵ₁) P) (size : DenseSize Lambda P)
    (pres : Preserves P) : Conclusions P :=
  reduction ((rigid cp r paint pr).reduce cp u all g cc size pres)

theorem ccc_conclusion [Nonempty P] (r : Protected e T P)
    (paint : Paints e T f) (pr : Primal e T P)
    (u : e.Single) (all : ∀ z, e.Covers z) (g : Diamond e.guess)
    (cc : ChainCondition ℵ₁ P) (size : DenseSize Lambda P) : Conclusions P :=
  reduction ((rigid (cp_cc cc) r paint pr).ccc u all g cc size)

end OmegaAD.Tree
