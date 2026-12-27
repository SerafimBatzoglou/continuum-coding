import SingularCohenBase
/-! Actual Boolean names for the quotient. The labels are checked ordinals.
The quotient of a preorder may itself be a preorder. -/
noncomputable section
open scoped Flypitch bSet
namespace Singular.Factors
open Continuum SmallName Internal Cardinal Value
variable {P R : Type} [Preorder P] [Preorder R] [Nonempty R] {μ : Cardinal.{0}}
  (π : Projection P R) (e : P ↪ Continuum.Index μ)

def point (R : Type) [Preorder R] [Nonempty R] (p : P) : Obj R := slot R (e p)
def tail : Obj R := .mk P (point e R) (fun p => cone (π.proj p))
abbrev Ordered (P : Type) [Preorder P] := {t : P × P // t.1 ≤ t.2}
def graph : Obj R := .mk (Ordered P)
    (fun t => bSet.pair (point e R t.val.1) (point e R t.val.2))
    (fun t => cone (π.proj t.val.1))

def leName (x y : Obj R) := bSet.pair x y ∈ᴮ graph π e

variable {q : R} {x y z : Obj R}

theorem member (h : (x ∈ᴮ tail π e).atCond q) :
    dense q fun s => ∃ p, s ≤ π.proj p ∧ (x =ᴮ point e R p).atCond s := by
  intro r l
  obtain ⟨s,k,p,hp,b⟩ := (raw_member ..).mp h r l
  change P at p
  change (cone (π.proj p)).atCond s at hp
  obtain ⟨t,u,d⟩ := hp s le_rfl
  exact ⟨t,u.trans k,p,d,Value.down _ u b⟩

theorem belongs {p : P} (l : q ≤ π.proj p) :
    (point e R p ∈ᴮ tail π e).atCond q :=
  entry_mem (tail π e) p (show (cone (π.proj p)).atCond q from
    fun r k => ⟨r,le_rfl,k.trans l⟩)

theorem edge {a b : P} (l : q ≤ π.proj a) (t : a ≤ b) :
    (leName π e (point e R a) (point e R b)).atCond q :=
  entry_mem (graph π e) (show Ordered P from ⟨(a,b),t⟩)
    (show (cone (π.proj a)).atCond q from fun r k => ⟨r,le_rfl,k.trans l⟩)

theorem readEdge (h : (leName π e x y).atCond q) :
    dense q fun s => ∃ a b, a ≤ b ∧ s ≤ π.proj a ∧
      (x =ᴮ point e R a).atCond s ∧ (y =ᴮ point e R b).atCond s := by
  intro r l
  obtain ⟨s,k,i,hp,f⟩ := (raw_member ..).mp h r l
  change Ordered P at i
  change (cone (π.proj i.val.1)).atCond s at hp
  obtain ⟨t,u,d⟩ := hp s le_rfl
  have b := SmallName.pair_eq (show (bSet.pair x y =ᴮ
    bSet.pair (point e R i.val.1) (point e R i.val.2)).atCond s from f)
  exact ⟨t,u.trans k,_,_,i.property,d,Value.down _ u b.1,Value.down _ u b.2⟩

omit [Preorder P] in
theorem label {a b : P} (h : (point e R a =ᴮ point e R b).atCond q) : a = b :=
  e.injective (slot_eq h)

theorem reflects {a b : P}
    (h : (leName π e (point e R a) (point e R b)).atCond q) : a ≤ b := by
  obtain ⟨_,_,_,_,d,_,f,g⟩ := readEdge π e h q le_rfl
  rwa [label e f,label e g]

theorem typed (h : (leName π e x y).atCond q) :
    (x ∈ᴮ tail π e).atCond q ∧ (y ∈ᴮ tail π e).atCond q := by
  rw [← inf_at]
  apply Value.regular
  intro r k
  obtain ⟨s,l,a,b,t,u,f,g⟩ := readEdge π e h r k
  exact ⟨s,l,mem_subst (eq_flip f) (eq_refl _ _) (belongs π e u),
    mem_subst (eq_flip g) (eq_refl _ _) (belongs π e (u.trans (π.mono t)))⟩

theorem refl (h : (x ∈ᴮ tail π e).atCond q) : (leName π e x x).atCond q := by
  apply Value.regular
  intro r k
  obtain ⟨s,l,a,t,u⟩ := member π e h r k
  exact ⟨s,l,mem_subst (eq_flip (pair_of_eq u u)) (eq_refl _ _) (edge π e t le_rfl)⟩

theorem trans (h : (leName π e x y).atCond q) (g : (leName π e y z).atCond q) :
    (leName π e x z).atCond q := by
  apply Value.regular
  intro r k
  obtain ⟨s,l,a,b,t,u,v,w⟩ := readEdge π e h r k
  obtain ⟨d,i,c,f,m,_,j,n⟩ := readEdge π e g s (l.trans k)
  obtain rfl := label e (eq_trans (eq_flip (Value.down _ i w)) j)
  exact ⟨d,i.trans l,mem_subst (eq_flip (pair_of_eq (Value.down _ i v) n)) (eq_refl _ _)
    (edge π e (i.trans u) (t.trans m))⟩

theorem existsTail (h : DenseImage π) : (⨆ x, x ∈ᴮ tail π e) = ⊤ := by
  apply top_unique
  intro r _
  apply (some_at ..).mpr
  intro s _
  obtain ⟨p,k⟩ := h s
  exact ⟨_,k,_,belongs π e (p := p) le_rfl⟩

theorem sizeTail : Internal.compare (tail π e) (ground R μ.ord) = ⊤ := by
  apply top_unique
  intro r _
  let a := point e R
  have sub (x : Obj R) (s : R) (m : (x ∈ᴮ tail π e).atCond s) :
      (x ∈ᴮ family a).atCond s := by
    apply (family_mem ..).mpr
    intro t k
    obtain ⟨d,l,p,_,v⟩ := member π e m t k
    exact ⟨d,l,p,v⟩
  have c := explicit_cover a e r
  apply le_cone.mp
  apply le_iSup_of_le (family fun i => bSet.pair (a i) (slot R (e i)))
  rw [le_cone,cover_iff]
  exact ⟨fun x s k m => c.1 x s k (sub _ _ m),
    fun x y i s k m n => c.2 x y i s k (sub _ _ m) (sub _ _ n)⟩

end Singular.Factors
end
