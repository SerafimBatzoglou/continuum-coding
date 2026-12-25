import Continuum.TrackedSteps

/-! # The stable upper height has no short cofinal sequence -/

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

theorem Trace.available (F : Trace a u) (l : p ≤ a.first) :
    ∃ q ≤ p, ∃ d ∈ F.front.labels, q ≤ d.first := by
  obtain ⟨d,m,q,k,v⟩ := F.front.pred p l
  exact ⟨q,k,d,m,v⟩

def CofinalAt (H : Index θ → Trace a u) (c : Stage P θ ρ I) :=
  ∀ i < c.height, ∀ p ≤ c.first, ∃ q ≤ p, ∃ t d, d ∈ (H t).front.labels ∧ q ≤ d.first ∧
    i < d.height

theorem History.limit (v : History id H) (reg : θ.IsRegular) (gap : θ < ρ) (f : (G).Fuses τ) :
    ∃ c ≤ a, Above H c ∧ CofinalAt H c := by
  obtain ⟨d,k,_,up⟩ := v.ordered.lower f ((mk_ord_toType _).trans_lt gap) (le_refl a.first)
  let A := {h | ∃ p ≤ d.first, ∀ t x, x ∈ (H t).front.labels → Compatible p x.first → x.height ≤ h}
  have top : d.height ∈ A := ⟨_,le_rfl,fun t x m co => (up t x m co).1.le⟩
  obtain ⟨h,⟨p,l,g⟩,least⟩ := wellFounded_lt.has_min A ⟨_,top⟩
  have hd := le_of_not_gt (least _ top)
  have pa := l.trans k.first
  have lower (t x) (m : x ∈ (H t).front.labels) (co : Compatible p x.first) : x.height < h := by
    obtain ⟨r,y,z⟩ := co
    obtain ⟨j,e⟩ := later_stage reg t
    obtain ⟨q,w,b,n,bq⟩ := (H j).available (y.trans pa)
    exact (v.ordered t j e b n x m ⟨q,bq,w.trans z⟩).1.trans_le
      (g j b n ⟨q,w.trans y,bq⟩)
  obtain ⟨t⟩ := Index.nonempty reg.aleph0_le
  obtain ⟨q,w,x,m,n⟩ := (H t).available pa
  have ah : a.height ≤ h := ((H t).front.below x m).2.le.trans (g t x m ⟨q,w,n⟩)
  let c : Stage P θ ρ I := ⟨p,h,d.support,d.small,d.top,fun b m => ((d.good b m).down l).cut hd⟩
  refine ⟨c,⟨pa,ah,k.supp,fun b m => (k.same b m).down l⟩,?_,?_⟩
  · intro i x m co
    obtain ⟨r,y,z⟩ := co
    refine ⟨lower i x m ⟨r,y,z⟩,?_⟩
    intro b bc bx
    have bd : d.move b.first (bc.first.trans l) ≤ x :=
      (up i x m ⟨r,y.trans l,z⟩).2 _ (d.move_le _ _) bx
    exact ⟨bx,(lower i x m ⟨r,y,z⟩).le.trans bc.height,bd.supp.trans bc.supp,
      fun j u => (bd.same j u).trans ((bc.same j (bd.supp u)).cut (lower i x m ⟨r,y,z⟩).le)⟩
  intro i lt r d
  have bad : ¬ ∀ t x, x ∈ (H t).front.labels → Compatible r x.first → x.height ≤ i :=
    fun f => least i ⟨r,d.trans l,f⟩ lt
  push Not at bad
  obtain ⟨t,x,m,⟨q,k,n⟩,z⟩ := bad
  exact ⟨q,k,t,x,m,n,z⟩



theorem CofinalAt.long (co : CofinalAt H c) (v : History id H) (reg : θ.IsRegular)
    (bd : Bounded θ P) (ca : c ≤ a) (up : Above H c) : ¬ Short θ c.height := by
  rintro ⟨S,small,sub,cf⟩
  let A (i : S) t q := ∃ d ∈ (H t).front.labels, q ≤ d.first ∧ i.val < d.height
  obtain ⟨p,k,U,sz,e⟩ := bd.dense (p := c.first) small (F := A)
    (fun i => co _ (sub _ i.property)) (by
      rintro i t q r l ⟨d,m,n,g⟩
      exact ⟨d,m,l.trans n,g⟩)
  obtain ⟨t,bound⟩ := stage_bound reg sz Subtype.val
  obtain ⟨q,y,d,m,z⟩ := (H t).available (k.trans ca.first)
  obtain ⟨i,h,g⟩ := cf d.height (up t d m ⟨q,y.trans k,z⟩).1
  obtain ⟨r,u,j,w,x,n,l,f⟩ := e ⟨i,h⟩ q y
  have b : x.height < d.height := (v.ordered j t (bound ⟨j,w⟩) d m x n ⟨r,u.trans z,l⟩).1
  exact b.not_ge (g.trans f.le)

theorem CofinalAt.later (co : CofinalAt H c) (v : History id H) (ca : c ≤ a)
    (i : Index ρ) (lt : i < c.height) (t : Index θ) (l : p ≤ c.first) :
    ∃ q ≤ p, ∃ j ≥ t, ∃ d ∈ (H j).front.labels, q ≤ d.first ∧ i < d.height := by
  obtain ⟨q,w,j,d,m,z,h⟩ := co i lt p l
  rcases le_or_gt t j with e|e
  · exact ⟨q,w,j,e,d,m,z,h⟩
  obtain ⟨r,g,x,n,k⟩ := (H t).available ((w.trans l).trans ca.first)
  exact ⟨r,g.trans w,t,le_rfl,x,n,k,h.trans (v.ordered j t e x n d m ⟨r,k,g.trans z⟩).1⟩

end Stage
end Continuum.Preparation.Batch.Grove
end
