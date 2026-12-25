import Continuum.HeightFactors

/-! # Thinning named families over the closed factor and the chain condition quotient -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value Sealing
variable {θ ρ : Cardinal.{0}} {P R V X Y : Type} [Preorder P] [Preorder R]
    {p q : P} {r : R} {s : X → Set V} {idx : X → Index ρ}
    {W : X → R → Prop} {root : Set V} {π : Projection R P}

/-- The part of an antichain that can still be met over a smaller cone. -/
theorem restrict_anti (reg : RegularHeight ρ) (cl : ShortClosed ρ P) (cc : π.QuotientCC ρ)
    {T : Set R} (anti : T.Pairwise Incompatible) (p : P) :
    ∃ q ≤ p, ∃ u : Set T, #u < ρ ∧ ∀ x : T, Compatible q (π.proj x.val) → x ∈ u := by
  obtain ⟨q,l,u,m,h⟩ := few_labels reg cl cc id (fun x : T => x.val) p
    (fun x a => a ≤ π.proj x.val) (fun _ _ k => k) (by
      intro x y _ _ _ _ _ _ z a b _ _ _ _
      apply Subtype.ext
      by_contra ne
      exact anti x.property y.property ne ⟨z,a,b⟩)
  exact ⟨q,l,u,m,fun x ⟨_,a,b⟩ => h _ a x b⟩

def available (π : Projection R P) (r : R) (W : X → R → Prop) (x : X) (q : P) :=
  ∃ t ≤ r, W x t ∧ π.proj t ≤ q

theorem Room.over (room : Room θ s idx W root r) (π : Projection R P) :
    Room θ s idx (available π r W) root (π.proj r) := by
  intro q l b U sm
  obtain ⟨t,k,a⟩ := π.lift _ _ l
  obtain ⟨d,h,x,w,m,g,e⟩ := room t k b U sm
  exact ⟨q,le_rfl,x,⟨d,h.trans k,w,(π.mono h).trans a⟩,m,g,e⟩

theorem Abundant.over (h : Abundant idx W r) (π : Projection R P) :
    Abundant idx (available π r W) (π.proj r) := by
  intro q l b
  obtain ⟨t,k,a⟩ := π.lift _ _ l
  obtain ⟨d,j,x,w,m⟩ := h t k b
  exact ⟨q,le_rfl,x,⟨d,j.trans k,w,(π.mono j).trans a⟩,m⟩

theorem Room.return_to (A : Arithmetic θ ρ) (cl : ShortClosed ρ P) (cc : π.QuotientCC ρ)
    (down : ∀ x a b, b ≤ a → W x a → W x b)
    (room : Room θ s idx (available π r W) root p) :
    ∃ t ≤ r, Room θ s idx W root t := by
  by_contra! no
  let S := {a | a ≤ r ∧ ∃ b, ∃ U : Set V, #U ≤ θ ∧ Block s idx W root U b a}
  have dense (a) (l : a ≤ r) : ∃ t ≤ a, t ∈ S := by
    have h := no a l
    unfold Room at h
    push Not at h
    obtain ⟨t,k,b,U,sm,z⟩ := h
    exact ⟨t,k,k.trans l,b,U,sm,z⟩
  obtain ⟨T,sub,anti,pred⟩ := antichain S
  obtain ⟨q,l,u,m,g⟩ := restrict_anti A.high cl cc anti p
  choose b U sm bad using fun i : u => (sub i.val.property).2
  obtain ⟨a,high⟩ := A.high.strict_bound m b
  obtain ⟨v,k,x,⟨w,e,h,d⟩,lt,z,f⟩ := room q l a (⋃ i, U i)
    (Delta.union_bound A.reg.aleph0_le (A.small m) sm)
  obtain ⟨o,j,y⟩ := dense w e
  obtain ⟨t,n,c,i,ct⟩ := pred o y
  have cw := i.trans j
  let t' : T := ⟨t,n⟩
  let i' : u := ⟨t',g t' ⟨π.proj c,(π.mono cw).trans (d.trans k),π.mono ct⟩⟩
  exact bad i' c ct x (down _ _ _ cw h) ((high i').le.trans lt) z
    ((inter_subset_inter_right _ (subset_iUnion _ i')).trans f)



theorem Abundant.find_root (h : Abundant idx W r) (A : Arithmetic θ ρ) (f : Factors ρ R)
    (down : ∀ x a b, b ≤ a → W x a → W x b) (small : ∀ x, #(s x) < θ) :
    ∃ t ≤ r, ∃ root : Set V, #root < θ ∧ Room θ s idx W root t := by
  obtain ⟨P,_,π,cl,cc⟩ := f
  obtain ⟨_,_,root,sm,room⟩ := root_search A cl (h.over π) small
  obtain ⟨t,k,m⟩ := room.return_to A cl cc down
  exact ⟨t,k,root,sm,m⟩

theorem Room.refine (h : Room θ s idx W root r) (A : Arithmetic θ ρ) (f : Factors ρ R)
    (down : ∀ x a b, b ≤ a → W x a → W x b) (key : X → Y) (small : #Y ≤ θ) :
    ∃ t ≤ r, ∃ y, Room θ s idx (fun x a => W x a ∧ key x = y) root t := by
  obtain ⟨P,_,π,cl,cc⟩ := f
  obtain ⟨q,_,y,room⟩ := (h.over π).thin A cl key small
  have m : Room θ s idx (available π r (fun x a => W x a ∧ key x = y)) root q := by
    intro p l b v d
    obtain ⟨t,k,x,⟨⟨u,j,w,z⟩,e⟩,a,i,g⟩ := room p l b v d
    exact ⟨t,k,x,⟨u,j,⟨w,e⟩,z⟩,a,i,g⟩
  obtain ⟨t,k,u⟩ := m.return_to A cl cc (fun x a b l g => ⟨down x a b l g.1,g.2⟩)
  exact ⟨t,k,y,u⟩

end Continuum.Preparation
end
