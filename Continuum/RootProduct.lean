import Continuum.RootRows

/-! # Sealed product decisions on a common support root -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value Sealing
variable {θ ρ : Cardinal.{0}} {P R V X Y : Type} [Preorder P] [Preorder R]
    {p q : P} {s : X → Set V} {idx : X → Index ρ} {W : X → P → Prop} {root : Set V}

variable {I : Type} {Z : I → Stem ρ → Value P} {A : Arithmetic θ ρ}

theorem Room.pair (h : Room θ s idx W root p) (t : TreesAt A Z)
    (cl : ShortClosed ρ P) (small : ∀ x, #(s x) < θ)
    (down : ∀ x a b, b ≤ a → W x a → W x b)
    (u : Set I) (size : #u < θ) (f : X → u → Stem ρ)
    (ok : ∀ x q, W x q → root ⊆ s x → ∀ a : u, (Z a.val (f x a)).atCond q) :
    ∃ q ≤ p, ∃ x y, idx x ≠ idx y ∧ W x q ∧ W y q ∧ root ⊆ s x ∧ root ⊆ s y ∧
      s x ∩ s y ⊆ root ∧ ∃ z : u → Stem ρ, z ≤ f x ∧ z ≤ f y ∧
      ∀ a : u, (Z a.val (z a)).atCond q := by
  obtain ⟨F,hist⟩ := h.rows A cl small
  let g (i : Index ρ) (k : u) (a : (F i).row.dom) := f ((F i).val a) k
  let Y (i : Index ρ) (k : u) := chosen (F i).row (g i k)
  have valid (i) (k : u) (b : Stem ρ) : Y i k b ≤ Z k.val b := by
    intro q m
    apply Value.regular
    intro r l
    obtain ⟨v,d,a,n,rfl⟩ := m r l
    exact ⟨v,d,Value.down _ n (ok _ _ ((F i).ok a) ((F i).contains a) k)⟩
  obtain ⟨r,l,i,j,ne,v,w,z,zv,zw,m⟩ := t.product p u size Y
    (fun i k => chosen_total (F i).row (g i k)) (fun i k b q _ => valid i k b q)
  obtain ⟨a,ha,o,d,e⟩ := (F i).row.pred r l
  obtain ⟨b,hb,q,c,n⟩ := (F j).row.pred o (d.trans l)
  let a' : (F i).row.dom := ⟨a,ha⟩
  let b' : (F j).row.dom := ⟨b,hb⟩
  let x := (F i).val a'
  let y := (F j).val b'
  have dif : idx x ≠ idx y ∧ s x ∩ s y ⊆ root := by
    rcases lt_or_gt_of_ne ne with k|k
    · obtain ⟨u,v⟩ := hist i j k a' b' ⟨q,c.trans e,n⟩
      exact ⟨u.ne,v⟩
    · obtain ⟨u,v⟩ := hist j i k b' a' ⟨q,n,c.trans e⟩
      exact ⟨u.ne',fun _ m => v ⟨m.2,m.1⟩⟩
  have qr := c.trans d
  refine ⟨q,qr.trans l,x,y,dif.1,down _ _ _ (c.trans e) ((F i).ok a'),
    down _ _ _ n ((F j).ok b'),(F i).contains a',(F j).contains b',dif.2,z,?_,?_,
    fun k => Value.down _ qr (m k).2.2⟩
  · intro k
    exact (zv k).trans_eq (chosen_eq (F i).row (g i k) (a := a') (c.trans e)
      (Value.down _ qr (m k).1)).symm
  · intro k
    exact (zw k).trans_eq (chosen_eq (F j).row (g j k) (a := b') n
      (Value.down _ qr (m k).2.1)).symm

end Continuum.Preparation
end
