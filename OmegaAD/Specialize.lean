import OmegaAD.FiniteJoin

/-! The concrete finite-condition specialization step over an arbitrary
ccc base. Its coordinate order is extension of partial functions. -/
noncomputable section
namespace OmegaAD.Selection
open Continuum Value Set Cardinal Tree
variable {P : Type} [Preorder P] {p q : P} {T : Rel P} {x y : Piece}

def Allowed (T : Rel P) (p : P) (x : Piece) : Prop :=
  ∀ a b k, x.val a = some k → x.val b = some k → ((edge T a b)ᶜ).atCond p

abbrev Spec (T : Rel P) := {z : P × Piece // Allowed T z.1 z.2}

theorem Allowed.down (h : Allowed T p x) (l : q ≤ p) : Allowed T q x :=
  fun a b k u v => Value.down _ l (h a b k u v)

theorem Allowed.restrict (h : Allowed T p x) (l : x ≤ y) : Allowed T p y :=
  fun a b k u v => h a b k (Partial.mono l u) (Partial.mono l v)

theorem Allowed.join (h : Allowed T p x) (g : Allowed T p y)
    (e : Partial.Agree x y)
    (cross : ∀ a ∈ x.supp, a ∉ y.supp → ∀ b ∈ y.supp, b ∉ x.supp →
      ((edge T a b)ᶜ).atCond p ∧ ((edge T b a)ᶜ).atCond p) :
    Allowed T p (Partial.union x y) := by
  intro a b k u v
  have ax (l : a ∈ x.supp) : x.val a = some k :=
    ((Partial.left x y) _ l).symm.trans u
  have ay (l : a ∈ y.supp) : y.val a = some k :=
    (Partial.right e _ l).symm.trans u
  have bx (l : b ∈ x.supp) : x.val b = some k :=
    ((Partial.left x y) _ l).symm.trans v
  have by' (l : b ∈ y.supp) : y.val b = some k :=
    (Partial.right e _ l).symm.trans v
  have ma := Partial.used (Partial.mem u)
  have mb := Partial.used (Partial.mem v)
  by_cases ja : a ∈ x.supp
  · by_cases jb : b ∈ x.supp
    · exact h a b k (ax ja) (bx jb)
    · have yb := mb.resolve_left jb
      by_cases jc : a ∈ y.supp
      · exact g a b k (ay jc) (by' yb)
      · exact (cross a ja jc b yb jb).1
  · have ya := ma.resolve_left ja
    by_cases jb : b ∈ y.supp
    · exact g a b k (ay ya) (by' jb)
    · exact (cross b (mb.resolve_right jb) jb a ya ja).2

theorem compatible (h : Sparse T) (cc : ChainCondition ℵ₁ P)
    (g : I → P) (f : I → Piece) (a : ∀ i, Allowed T (g i) (f i)) :
    ∃ i j, i ≠ j ∧ ∃ q ≤ g i, q ≤ g j ∧ Partial.Agree (f i) (f j) ∧
      Allowed T q (Partial.union (f i) (f j)) := by
  obtain ⟨r,s,ht,sys,same,n,card⟩ := thin f
  let E (i : s) := (card i.val i.property).some
  let v (i : s) (j : Fin n) := (E i j).val
  have apart (i j : s) (ne : i ≠ j) (x y : Fin n) : v i x ≠ v j y := by
    intro e
    have hit : v i x ∈ (f j).supp := e.symm ▸ (E j y).property.1
    exact (E i x).property.2 (sys.2 i.val i.property j.val j.property
      (fun z => ne (Subtype.ext z)) ⟨(E i x).property.1,hit⟩)
  obtain ⟨ρ,unb,l⟩ := lower ht v apart
  obtain ⟨i,j,ne,q,k,m,w⟩ := pick_pair h cc (fun i : s => g i) v unb l
  have nij : i.val ≠ j.val := fun e => ne (Subtype.ext e)
  have ag : Partial.Agree (f i) (f j) :=
    fun x hx => same _ i.property _ j.property x (sys.2 _ i.property _ j.property nij hx)
  refine ⟨i,j,nij,q,k,m,ag,((a i).down k).join ((a j).down m) ag ?_⟩
  intro x hx ux y hy uy
  have d : x ∈ petal f r i := ⟨hx,fun xr => ux (sys.1 _ j.property xr)⟩
  have z : y ∈ petal f r j := ⟨hy,fun yr => uy (sys.1 _ i.property yr)⟩
  obtain ⟨b,sb⟩ := (E i).surjective ⟨x,d⟩
  obtain ⟨c,sc⟩ := (E j).surjective ⟨y,z⟩
  have t := w b c
  rw [show v i b = x from congrArg Subtype.val sb,show v j c = y from congrArg Subtype.val sc] at t
  exact t

theorem spec_ccc (h : Sparse T) (cc : ChainCondition ℵ₁ P) :
    ChainCondition ℵ₁ (Spec T) := by
  intro f
  obtain ⟨i,j,ne,q,k,m,a,b⟩ := compatible h cc (fun i => (f i).val.1)
    (fun i => (f i).val.2) (fun i => (f i).property)
  exact ⟨i,j,ne,⟨(q,_),b⟩,⟨k,Partial.left _ _⟩,⟨m,Partial.right a⟩⟩

end OmegaAD.Selection
