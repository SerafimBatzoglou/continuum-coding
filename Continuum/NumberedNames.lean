module

public import Continuum.Prescribe

/-! # Numbering trees whose nodes, levels and order are product names

Only the infinite levels are numbered. All labels are interpreted in
the base forcing, before the choice of side at an iteration coordinate.
-/

@[expose] public section
noncomputable section
namespace Continuum.Iteration
open Set Value FiniteHeight
open FiniteHeight.Tower.Eval (Bits Proper)

abbrev Label := Points 1

def height (γ : Mu) : Label :=
  Packing.lift Tower.Syntax.first_eq.ge (max firstLevel γ)

theorem height_mono : Monotone height := by
  intro γ δ h
  have l : max firstLevel γ ≤ max firstLevel δ := max_le_max le_rfl h
  apply le_of_not_gt
  intro lt
  apply l.not_gt
  rw [← Continuum.Index.rank_lt_rank] at lt ⊢
  simpa [height] using lt

structure NumberedName (P : Type) [Preorder P] where
  Z : Tower.Eval.Bits 1 P
  proper : ∀ p, Proper Z p
  above : ∀ p i j x, i < j → (Z 2 x i).atCond p →
    (⨆ y, Z 2 y j ⊓ Z 1 x y).atCond p
  num : Label → ℕ → Label → Value P
  total : ∀ p i n, height firstLevel ≤ i → (⨆ x, num i n x).atCond p
  valid : ∀ p i n x, (num i n x).atCond p → (Z 2 x i).atCond p
  bij : ∀ p i n m x y, (num i n x).atCond p → (num i m y).atCond p → (n = m ↔ x = y)
  covers : ∀ p i x, height firstLevel ≤ i → (Z 2 x i).atCond p → (⨆ n, num i n x).atCond p

namespace NumberedName
variable {P : Type} [Preorder P] {p q : P} {x y z : Label} {a b c : Point}
  (T : NumberedName P)

theorem inf (γ : Mu) : height firstLevel ≤ height γ := by
  unfold height
  rw [max_self]
  apply le_of_not_gt
  intro lt
  rw [← Continuum.Index.rank_lt_rank,Packing.lift_eq,Packing.lift_eq,
    Continuum.Index.rank_lt_rank] at lt
  exact (le_max_left _ _).not_gt lt

def node (a : Point) := T.num (height a.1) a.2

def Below (p : P) (x y : Label) := x = y ∨ (T.Z 1 y x).atCond p

def rel (a b : Point) : Value P :=
  close fun p => ∃ x y, (T.node a x).atCond p ∧ (T.node b y).atCond p ∧ T.Below p x y

theorem lower (h : T.Below p x y) (l : q ≤ p) : T.Below q x y :=
  h.imp_right (Value.down _ l)

theorem known (h : (T.node a x).atCond p) (k : (T.node b y).atCond p) (d : T.Below p x y) :
    (T.rel a b).atCond p := fun q l => ⟨q,le_rfl,x,y,Value.down _ l h,Value.down _ l k,T.lower d l⟩

theorem same (h : (T.node a x).atCond p) (k : (T.node a y).atCond p) : x = y :=
  (T.bij _ _ _ _ _ _ h k).mp rfl

theorem increasing {i j} (a : (T.Z 2 x i).atCond p) (b : (T.Z 2 y j).atCond p)
    (h : (T.Z 1 x y).atCond p) : i < j := by
  obtain ⟨r,l,u,v,m,n,k⟩ := (T.proper p).typed _ le_rfl _ _ h _ le_rfl
  rwa [(T.proper p).disjoint r l _ _ _ (Value.down _ l a) m,
    (T.proper p).disjoint r l _ _ _ (Value.down _ l b) n]

theorem trans (h : (T.rel a b).atCond p) (k : (T.rel b c).atCond p) :
    (T.rel a c).atCond p := by
  intro q l
  obtain ⟨r,d,x,y,u,v,g⟩ := h q l
  obtain ⟨s,f,w,z,m,n,t⟩ := k r (d.trans l)
  obtain rfl := T.same (Value.down _ f v) m
  refine ⟨s,f.trans d,x,z,Value.down _ f u,n,?_⟩
  rcases T.lower g f with rfl|xy
  · exact t
  rcases t with rfl|yz
  · exact Or.inr xy
  exact Or.inr ((T.proper s).trans s le_rfl _ _ _ yz xy)

theorem unique (a : Point) {γ : Mu} {n m : ℕ}
    (h : (T.rel a (γ,n)).atCond p) (k : (T.rel a (γ,m)).atCond p) : n = m := by
  obtain ⟨r,d,x,y,u,v,g⟩ := h p le_rfl
  obtain ⟨s,f,w,z,l,b,t⟩ := k r d
  obtain rfl := T.same (Value.down _ f u) l
  have vy := Value.down _ f v
  have yγ := T.valid _ _ _ _ vy
  have zγ := T.valid _ _ _ _ b
  apply (T.bij s (height γ) n m y z vy b).mpr
  rcases T.lower g f with rfl|xy
  · rcases t with rfl|xz
    · rfl
    · exact (lt_irrefl _ (T.increasing zγ yγ xz)).elim
  rcases t with rfl|xz
  · exact (lt_irrefl _ (T.increasing yγ zγ xy)).elim
  · exact (T.proper s).unique _ le_rfl _ _ _ _ yγ xy zγ xz

theorem linear (h : (T.rel a b).atCond p) (k : (T.rel a c).atCond p) (l : c.1 ≤ b.1) :
    (T.rel b c).atCond p := by
  intro q qp
  obtain ⟨r,d,x,y,u,v,g⟩ := h q qp
  obtain ⟨s,f,w,z,m,n,t⟩ := k r (d.trans qp)
  obtain rfl := T.same (Value.down _ f u) m
  have vy := Value.down _ f v
  have no : ¬ (T.Z 1 y z).atCond s := fun e =>
    (height_mono l).not_gt (T.increasing (T.valid _ _ _ _ vy) (T.valid _ _ _ _ n) e)
  rcases T.lower g f with rfl|xy
  · exact ⟨s,f.trans d,_,_,vy,n,t⟩
  rcases t with rfl|xz
  · exact (no xy).elim
  rcases (T.proper s).linear s le_rfl y z x xy xz with e|o
  · exact ⟨s,f.trans d,_,_,vy,n,Or.inl e⟩
  obtain ⟨w,ws,hz⟩ := o s le_rfl
  rcases hz with bad|yes
  · exact ((height_mono l).not_gt (T.increasing (T.valid _ _ _ _ (Value.down _ ws vy))
      (T.valid _ _ _ _ (Value.down _ ws n)) bad)).elim
  · exact ⟨w,ws.trans (f.trans d),_,_,Value.down _ ws vy,Value.down _ ws n,Or.inr yes⟩


theorem decide (a : Point) (p : P) : ∃ q ≤ p, ∃ x, (T.node a x).atCond q :=
  (some_at ..).mp (T.total p _ a.2 (inf a.1)) p le_rfl

theorem extend (p : P) (a : Point) (γ : Mu) (l : a.1 ≤ γ) :
    ∃ q ≤ p, ∃ n, (T.rel (γ,n) a).atCond q := by
  obtain ⟨q,k,x,m⟩ := T.decide a p
  have v : (T.Z 2 x (height a.1)).atCond q := T.valid _ _ _ _ m
  rcases (height_mono l).eq_or_lt with eq|lt
  · rw [eq] at v
    obtain ⟨r,d,n,h⟩ := (some_at ..).mp (T.covers q _ x (inf γ) v) q le_rfl
    exact ⟨r,d.trans k,n,T.known h (Value.down _ d m) (Or.inl rfl)⟩
  obtain ⟨r,d,y,h,u⟩ := (some_at ..).mp (T.above q _ _ x lt v) q le_rfl
  obtain ⟨s,f,n,b⟩ := (some_at ..).mp (T.covers r _ y (inf γ) h) r le_rfl
  exact ⟨s,f.trans (d.trans k),n,
    T.known b (Value.down _ (f.trans d) m) (Or.inr (Value.down _ f u))⟩

theorem restrict (p : P) (a : Point) (γ : Mu) (l : γ ≤ a.1) :
    ∃ q ≤ p, ∃ n, (T.rel a (γ,n)).atCond q := by
  obtain ⟨q,k,x,m⟩ := T.decide a p
  have v : (T.Z 2 x (height a.1)).atCond q := T.valid _ _ _ _ m
  rcases (height_mono l).eq_or_lt with eq|lt
  · rw [← eq] at v
    obtain ⟨r,d,n,h⟩ := (some_at ..).mp (T.covers q _ x (inf γ) v) q le_rfl
    exact ⟨r,d.trans k,n,T.known (Value.down _ d m) h (Or.inl rfl)⟩
  obtain ⟨r,d,y,h,u⟩ := (some_at ..).mp ((T.proper q).previous q le_rfl _ _ x lt v) q le_rfl
  obtain ⟨s,f,n,b⟩ := (some_at ..).mp (T.covers r _ y (inf γ) h) r le_rfl
  exact ⟨s,f.trans (d.trans k),n,
    T.known (Value.down _ (f.trans d) m) b (Or.inr (Value.down _ f u))⟩

def numbered : Tree P where
  rel := T.rel
  refl p x := by
    intro q _
    obtain ⟨r,d,y,h⟩ := T.decide x q
    exact ⟨r,d,y,y,h,h,Or.inl rfl⟩
  trans := T.trans
  unique := T.unique _
  linear := T.linear
  normal := T.extend
  previous := T.restrict

/-- The numbered part is dense even at a node on a finite level. -/
theorem cofinal {i : Label} (m : (T.Z 2 x i).atCond p) :
    ∃ q ≤ p, ∃ a y, (T.node a y).atCond q ∧ T.Below q y x := by
  rcases lt_or_ge i (height firstLevel) with lt|l
  · obtain ⟨q,k,y,u,v⟩ := (some_at ..).mp (T.above p _ _ x lt m) p le_rfl
    obtain ⟨r,d,n,h⟩ := (some_at ..).mp (T.covers q _ y le_rfl u) q le_rfl
    exact ⟨r,d.trans k,(firstLevel,n),y,h,Or.inr (Value.down _ d v)⟩
  · let γ := Tower.Syntax.mu i
    have high : firstLevel ≤ γ := by
      apply le_of_not_gt
      intro lt
      apply l.not_gt
      rw [← Continuum.Index.rank_lt_rank,height,Packing.lift_eq,max_self]
      rw [← Continuum.Index.rank_lt_rank] at lt
      exact (Packing.lift_eq Tower.Syntax.first_eq.le i).symm.trans_lt lt
    have eq : height γ = i := by
      unfold height
      rw [max_eq_right high]
      exact Tower.Syntax.mu.symm_apply_apply i
    obtain ⟨q,d,n,h⟩ := (some_at ..).mp (T.covers p _ x l m) p le_rfl
    exact ⟨q,d,(γ,n),x,show (T.num (height γ) n x).atCond q by rw [eq]; exact h,Or.inl rfl⟩

end NumberedName
end Continuum.Iteration
end
