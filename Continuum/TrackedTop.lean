import Continuum.TrackedCofinality

/-! # Exactly the tracked paths suffice to cover the earlier levels -/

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

theorem labels (inf : ℵ₀ ≤ θ) : Nonempty (Index θ ≃ Tag θ) := by
  apply Cardinal.eq.mp
  simp only [Tag,mk_prod,lift_id,mk_ord_toType,mul_eq_self inf]

def lastLevel (E : Index θ ≃ Tag θ) (H : Index θ → Trace a u) (c : Stage P θ ρ I) (b : u) :
    Level P θ ρ := fun l => unite (old id H c b (E l))

theorem History.last_agree (v : History id H) (sub : u ⊆ a.support) (up : Above H c)
    (m : d ∈ (H t).front.labels) (l : p ≤ c.first) (z : p ≤ d.first)
    (b : u) (k : Index θ) (e : (E k).1 ≤ t) :
    Agree p d.height (lastLevel E H c b k) ((H t).line d b (E k)) :=
  (v.prefixes sub up b (E k)).agree l ⟨l,t,e,d,m,z,rfl,rfl⟩

theorem History.last_equal (v : History id H) (sub : u ⊆ a.support) (ca : c ≤ a)
    (up : Above H c) (co : CofinalAt H c) (m : ∀ t, Meets W t (H t))
    (b : u) (lt : i < c.height) : Equal c.first i (c.top b.val) (lastLevel E H c b) := by
  apply Equal.of_entries
  · intro k
    apply Through.dense
    intro q l
    obtain ⟨r,y,t,e,d,n,z,g⟩ := co.later v ca i lt (E k).1 l
    have f := v.prefixes sub up b (E k)
    exact ⟨r,y,((f.valid r (y.trans l) _ _
      ⟨y.trans l,t,e,d,n,z,rfl,rfl⟩).cut g.le).change
        ((v.last_agree sub up n (y.trans l) z b k e).symm.cut g.le)⟩
  intro k q l
  obtain ⟨r,y,t,d,n,z,g⟩ := co i lt q l
  have cd : c.move r (y.trans l) ≤ d :=
    (up t d n ⟨r,y.trans l,z⟩).2 _ (c.move_le _ _) z
  have da := ((H t).front.below d n).1
  have e : Equal r d.height (d.top b.val) (c.top b.val) :=
    cd.same b.val (da.supp (sub b.property))
  obtain ⟨s,w,j,h⟩ := ((e r le_rfl _).mpr (.entry _ _ _ k)) r le_rfl
  obtain ⟨o,f⟩ := E.surjective (t,j)
  have a := v.last_agree (E := E) sub up n (y.trans l) z b o (by rw [f])
  rw [f,(m t d n).1] at a
  exact ⟨s,w.trans y,o,(h.trans (a.down w).symm).cut g.le⟩



def Last (E : Index θ ≃ Tag θ) (H : Index θ → Trace a u) (c : Stage P θ ρ I) :=
  ∀ t d, d ∈ (H t).front.labels → ∀ p ≤ c.first, p ≤ d.first → ∀ b : u, ∀ k, (E k).1 ≤ t →
    Agree p d.height (c.top b.val k) ((H t).line d b (E k))

theorem Acts.cap (w : Acts a W) (s : Resources P θ ρ) (f : (G).Fuses τ)
    (reg : θ.IsRegular) (gap : θ < ρ) (sub : u ⊆ a.support) (E : Index θ ≃ Tag θ) :
    ∃ H : Index θ → Trace a u, (∀ t, Meets W t (H t)) ∧
      ∃ z ≤ a, Above H z ∧ Last E H z := by
  classical
  obtain ⟨H,v,m⟩ := w.history s f gap sub
  obtain ⟨c,ca,up,co⟩ := v.limit reg gap f
  have long := co.long v reg s.bounded ca up
  let top (b : I) := if g : b ∈ u then lastLevel E H c ⟨b,g⟩ else c.top b
  have eq (b : u) : top b.val = lastLevel E H c b := dite_eq_left b.property
  have same (b : I) (i) (t : i < c.height) : Equal c.first i (c.top b) (top b) := by
    by_cases g : b ∈ u
    · rw [show top b = _ from eq ⟨b,g⟩]
      exact v.last_equal sub ca up co m ⟨b,g⟩ t
    rw [show top b = _ from dite_eq_right g]
    exact fun _ _ _ => Iff.rfl
  have ok (b) (n : b ∈ c.support) : Good c.first c.height (top b) := by
    intro i l h
    have lt := l.lt_of_ne (by rintro rfl; exact long h)
    exact ((c.good b n).cut l |>.change (same b i lt)) _ le_rfl h
  let z : Stage P θ ρ I := ⟨c.first,c.height,c.support,c.small,top,ok⟩
  obtain ⟨t⟩ := Index.nonempty s.inf
  obtain ⟨p,l,d,n,y⟩ := (H t).available ca.first
  have lt : a.height < c.height := ((H t).front.below d n).2.trans (up t d n ⟨p,l,y⟩).1
  refine ⟨H,m,z,⟨ca.first,ca.height,ca.supp,fun b g =>
    (ca.same b g).trans (same b _ lt)⟩,?_,?_⟩
  · intro i x g r
    obtain ⟨h,k⟩ := up i x g r
    refine ⟨h,?_⟩
    intro y yz yx
    have e : c.move y.first yz.first ≤ x := k _ (c.move_le _ _) yx
    refine ⟨yx,h.le.trans yz.height,e.supp.trans yz.supp,?_⟩
    intro b j
    exact ((e.same b j).trans ((same b _ h).down yz.first)).trans
      ((yz.same b (e.supp j)).cut h.le)
  intro i x g p l r b k y
  change Agree p _ (top b.val k) _
  rw [eq b]
  exact v.last_agree sub up g l r b k y

end Stage
end Continuum.Preparation.Batch.Grove
end
