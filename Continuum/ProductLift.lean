import Continuum.ClosedProjection
import Continuum.StageTruth

/-! # Full product independence after a closed quotient -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing

variable {θ ρ κ μ : Cardinal.{0}} {P R I S : Type} [Preorder P] [Preorder R] [Preorder S]
    {π : Projection R P} {A : Arithmetic θ ρ} {Z : I → Stem ρ → Value P}

variable {x : R} {D : R → Prop}

def chosen (W : π.Row x D) (f : W.dom → I) (y : I) : Value P :=
  close fun p => ∃ a : W.dom, p ≤ a.val ∧ f a = y

theorem chosen_total (W : π.Row x D) (f : W.dom → I) :
    (⨆ y, chosen W f y).atCond (π.proj x) := by
  apply (some_at ..).mpr
  intro p l
  obtain ⟨q,m,r,k,u⟩ := W.pred p l
  exact ⟨r,k,f ⟨q,m⟩,fun s d => ⟨s,le_rfl,⟨q,m⟩,d.trans u,rfl⟩⟩

theorem chosen_eq (W : π.Row x D) (f : W.dom → I) {a : W.dom} {y : I}
    {p : P} (l : p ≤ a.val) (m : (chosen W f y).atCond p) : f a = y := by
  obtain ⟨q,k,b,u,e⟩ := m p le_rfl
  have eq : a = b := Subtype.ext (by
    by_contra n
    exact W.anti a.property b.property n ⟨q,k.trans l,u⟩)
  exact eq ▸ e

theorem chosen_mem (W : π.Row x D) (f : W.dom → I) (N : I → Value P)
    (h : ∀ a, (N (f a)).atCond (π.proj (W.val a))) (y : I) :
    chosen W f y ≤ N y := by
  intro p m
  apply Value.regular
  intro q l
  obtain ⟨r,k,a,u,rfl⟩ := m q l
  exact ⟨r,k,Value.down _ (u.trans (W.active a)) (h a)⟩

def pullTrees (π : Projection R P) (Z : I → Stem ρ → Value P) :=
  fun i s => pull π (Z i s)

theorem initial_lift (π : Projection R P) (h : TreesAt A Z) (r : R) (i : I) (j : Index ρ) :
    ∃ s ≤ r, ∃ a : Approx θ ρ, j ≤ a.height ∧
      ∀ t ≤ s, ∀ w : Stem ρ, w.ht ≤ j → ((pullTrees π Z i w).atCond t ↔ w ∈ a.body) := by
  obtain ⟨p,k,a,l,m⟩ := h.initial (π.proj r) i j
  obtain ⟨s,e,u⟩ := π.lift r p k
  exact ⟨s,e,a,l,fun t v => m _ ((π.mono v).trans u)⟩



theorem follow_pair {E : Index ρ → R → Prop} {H : ∀ i, π.Row x (E i)}
    (hist : ∀ j k, j < k → (H k).Follows (H j)) {j k : Index ρ} (ne : j ≠ k)
    {a : (H j).dom} {b : (H k).dom} {p : P} (pa : p ≤ a.val) (pb : p ≤ b.val) :
    ∃ r : R, π.proj r ≤ p ∧ r ≤ (H j).val a ∧ r ≤ (H k).val b := by
  rcases lt_or_gt_of_ne ne with l|l
  · obtain ⟨r,u,v⟩ := π.lift _ p (pb.trans ((H k).active _))
    exact ⟨r,v,u.trans (hist _ _ l b a ⟨p,pb,pa⟩),u⟩
  · obtain ⟨r,u,v⟩ := π.lift _ p (pa.trans ((H j).active _))
    exact ⟨r,v,u,u.trans (hist _ _ l a b ⟨p,pa,pb⟩)⟩

theorem TreesAt.lift_closed (h : TreesAt A Z) (cl : ShortClosed ρ P)
    (over : π.ClosedOver ρ) : TreesAt A (pullTrees π Z) := by
  refine ⟨initial_lift π h,?_⟩
  intro x u small X total valid
  let D (j : Index ρ) (r : R) := ∃ f : u → Stem ρ, ∀ i, (X j i (f i)).atCond r
  have many (j : Index ρ) (r : R) (l : r ≤ x) : ∃ s ≤ r, D j s := by
    obtain ⟨s,k,g⟩ := Batch.together A.high (over.closed cl) (small.trans A.lt) r
      (fun i t => ∃ w, (X j i w).atCond t)
      (fun i t b => (some_at ..).mp (total j i) t (b.trans l))
      (fun _ _ _ b m => m.imp fun _ => Value.down _ b)
    exact ⟨s,k,Classical.axiomOfChoice g⟩
  obtain ⟨H,hist⟩ := Projection.history A.high cl over many
  choose f hf using fun j a => (show ∃ w : u → Stem ρ, ∀ i, (X j i (w i)).atCond ((H j).val a)
    from (H j).hits a)
  let y (j : Index ρ) (i : u) := chosen (H j) (fun a => f j a i)
  have ok (j) (i : u) (s : Stem ρ) : y j i s ≤ Z i.val s :=
    chosen_mem (H j) (fun a => f j a i) (Z i.val) (fun a => valid j i _ ((H j).val a) ((H j).below a) (hf j a i)) s
  obtain ⟨p,l,j,k,ne,v,w,z,zv,zw,t⟩ := h.product (π.proj x) u small y
    (fun j i => chosen_total _ _) (fun j i s q _ => ok j i s q)
  obtain ⟨a,ha,q,m,b⟩ := (H j).pred p l
  obtain ⟨c,hc,r,o,e⟩ := (H k).pred q (m.trans l)
  let a' : (H j).dom := ⟨a,ha⟩
  let c' : (H k).dom := ⟨c,hc⟩
  obtain ⟨s,sr,sj,sk⟩ := follow_pair hist ne (a := a') (b := c') (o.trans b) e
  refine ⟨s,sj.trans ((H j).below _),j,k,ne,v,w,z,zv,zw,?_⟩
  intro i
  have rp := o.trans m
  have vi := chosen_eq (H j) (fun a => f j a i) (a := a') (o.trans b)
    (Value.down _ rp (t i).1)
  have wi := chosen_eq (H k) (fun a => f k a i) (a := c') e (Value.down _ rp (t i).2.1)
  exact ⟨vi ▸ Value.down _ sj (hf j a' i),wi ▸ Value.down _ sk (hf k c' i),
    (Z i.val (z i)).down (sr.trans rp) (t i).2.2⟩

end Continuum.Preparation
end
