import Continuum.ShortNodeChains

/-! # Off-branch successors and the chain condition on one coordinate -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


variable {B : Levels P θ ρ} {v w : Node θ ρ}

def CofinalPath (B : Levels P θ ρ) (p : P) (x : Path P ρ) := ∀ i, Through p i (B i) x

def Off (B : Levels P θ ρ) (x : Path P ρ) (i : Index ρ) (v : Node θ ρ) (q : P) :=
  i < v.1 ∧ Agree q i x (branchAt B v) ∧ ∀ r ≤ q, ¬ Same r (x i) (branchAt B v i)

theorem Off.down (m : Off B x i v p) (l : q ≤ p) : Off B x i v q :=
  ⟨m.1,m.2.1.down l,fun _ d => m.2.2 _ (d.trans l)⟩

theorem Off.apart (m : Off B x i v p) (n : Off B x j w p) (t : i < j)
    (a : Agree p (min v.1 w.1) (branchAt B v) (branchAt B w)) : False :=
  m.2.2 p le_rfl (fun r l => (n.2.1 i t r l).trans
    (a i (lt_min m.1 (t.trans n.1)) r l).symm)

theorem Tree.off (g : Tree B) (inf : ℵ₀ ≤ θ) (reg : RegularHeight ρ)
    (path : CofinalPath B p x) (i : Index ρ) (l : q ≤ p) :
    ∃ r ≤ q, ∃ v, Off B x i v r := by
  have := reg.no_max
  obtain ⟨k,t⟩ := exists_gt i
  obtain ⟨j,d,min⟩ := wellFounded_lt.has_min (Ioi i) ⟨k,t⟩
  have through := (g.same p i j (le_of_lt d) p le_rfl x).mp (path i)
  have child' (b) := (g.good p j).split inf d le_rfl
    (fun _ lt => le_of_not_gt (fun v => min _ v lt)) through b
  obtain ⟨s,h,m|m⟩ := (x i).casesAt q
  · obtain ⟨r,u,a,e⟩ := (child' false).down (h.trans l) s le_rfl
    refine ⟨r,u.trans h,(j,a),d,(child_before _ _ _ false).trans (e.cut (le_of_lt d)),?_⟩
    intro z y w
    have f := (e i d z y).mpr ((w z le_rfl).mp (Value.down _ (y.trans u) m))
    rw [child,ite_eq_left rfl] at f
    exact Bool.false_ne_true f
  obtain ⟨r,u,a,e⟩ := (child' true).down (h.trans l) s le_rfl
  refine ⟨r,u.trans h,(j,a),d,(child_before _ _ _ true).trans (e.cut (le_of_lt d)),?_⟩
  intro z y w
  apply m z (y.trans u)
  apply (w z le_rfl).mpr
  apply (e i d z y).mp
  rw [child,ite_eq_left rfl]
  exact rfl

def SingleCC (B : Levels P θ ρ) (p : P) :=
  ∀ X : Index ρ → Node θ ρ → Value P,
    (∀ j, (⨆ v, X j v).atCond p) →
    ∃ q ≤ p, ∃ i j, i < j ∧ ∃ v w, (X i v).atCond q ∧ (X j w).atCond q ∧
      Agree q (min v.1 w.1) (branchAt B v) (branchAt B w)

theorem SingleCC.no_path (cc : SingleCC B p) (g : Tree B) (inf : ℵ₀ ≤ θ)
    (reg : RegularHeight ρ) (path : CofinalPath B p x) : False := by
  let X i v := Value.close (Off B x i v)
  obtain ⟨q,l,i,j,t,v,w,m,n,e⟩ := cc X (by
    intro i
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,d,v,h⟩ := g.off inf reg path i l
    exact ⟨r,d,v,fun _ k => ⟨_,le_rfl,h.down k⟩⟩)
  obtain ⟨r,k,a⟩ := m q le_rfl
  obtain ⟨z,d,b⟩ := n r k
  exact (a.down d).apart b t (e.down (d.trans k))

theorem ProductCC.single {L : I → Levels P θ ρ} (cc : ProductCC L) (inf : ℵ₀ ≤ θ)
    (i : I) (p : P) : SingleCC (L i) p := by
  intro X tot
  obtain ⟨q,d,j,k,t,m⟩ := cc {i} (by rw [mk_singleton]; exact one_lt_aleph0.trans_le inf)
    (fun j _ => X j) p (fun j _ => tot j)
  obtain ⟨r,l,g⟩ := m ⟨i,rfl⟩ q le_rfl
  exact ⟨r,l.trans d,j,k,t,g⟩

end Continuum.Preparation.Batch.Grove
end
