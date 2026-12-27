import SingularAdaptProject
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt
open Continuum Value Cardinal Set Preparation Preparation.Batch BooleanTest
open Iteration.Prescribe (compose)
local notation "H₁" => Continuum.Index ℵ₁
local notation "Ix" => Continuum.Index
variable {P R I J S : Type} [Preorder P] [Preorder R] [Preorder S]
  {π : Projection R P} {p : P} {r : R} {θ ρ κ τ : Cardinal.{0}}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Grove (Levels moveTree agree_iff Node ProductCC)

theorem productAt (reg : RegularHeight ρ) (gap : θ < ρ) (cl : ShortClosed ρ P)
    (over : π.ClosedOver ρ) {B : J → Levels P θ ρ} (cc : ProductCC B) :
    ProductCC (fun j => moveTree π (B j)) := by
  intro u small X x total
  let D (j : Ix ρ) (r : R) := ∃ f : u → Node θ ρ, ∀ i, (X j i (f i)).atCond r
  have many (j : Ix ρ) (r : R) (l : r ≤ x) : ∃ s ≤ r, D j s := by
    obtain ⟨s,k,g⟩ := together reg (over.closed cl) (small.trans gap) r
      (fun i t => ∃ w, (X j i w).atCond t)
      (fun i t b => (some_at ..).mp (total j i) t (b.trans l))
      (fun _ _ _ b m => m.imp fun _ => Value.down _ b)
    exact ⟨s,k,Classical.axiomOfChoice g⟩
  obtain ⟨H,hist⟩ := Projection.history reg cl over many
  choose f hf using fun j a => (show ∃ w : u → Node θ ρ, ∀ i, (X j i (w i)).atCond ((H j).val a)
    from (H j).hits a)
  let Y (j : Ix ρ) (i : u) := chosen (H j) (fun a => f j a i)
  obtain ⟨p,l,j,k,lt,t⟩ := cc u small Y (π.proj x) (fun j i => chosen_total _ _)
  obtain ⟨a,ha,q,m,b⟩ := (H j).pred p l
  obtain ⟨c,hc,r,o,e⟩ := (H k).pred q (m.trans l)
  let a' : (H j).dom := ⟨a,ha⟩
  let c' : (H k).dom := ⟨c,hc⟩
  obtain ⟨s,sr,sj,sk⟩ := follow_pair hist lt.ne (a := a') (b := c') (o.trans b) e
  refine ⟨s,sj.trans ((H j).below _),j,k,lt,?_⟩
  intro i z d
  have zr := (π.mono d).trans sr
  obtain ⟨v,n,y,w,vy,vw,h⟩ := t i _ (zr.trans (o.trans m))
  obtain ⟨z',g,u'⟩ := π.lift z v n
  have vi := chosen_eq (H j) (fun a => f j a i) (a := a') (n.trans (zr.trans (o.trans b))) vy
  have wi := chosen_eq (H k) (fun a => f k a i) (a := c') (n.trans (zr.trans e)) vw
  exact ⟨z',g,y,w,vi ▸ Value.down _ (g.trans (d.trans sj)) (hf j a' i),
    wi ▸ Value.down _ (g.trans (d.trans sk)) (hf k c' i),agree_iff.mpr (h.down u')⟩

end Singular.Signal.Adapt
end
