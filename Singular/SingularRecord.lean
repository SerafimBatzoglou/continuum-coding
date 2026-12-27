import SingularCanonical
/-! The record omits the side tag on a branch node, and stores one bits
    only. Its actual Boolean generators recover exactly Generated. -/
namespace SingularProduct
open Continuum Set
variable (T : Trees)

noncomputable def sideVal (ξ : Bits) (b : Bool) := Value.close (bit T ξ b)
theorem sideAt (ξ : Bits) (b : Bool) (p : All T) :
    (sideVal T ξ b).atCond p ↔ bit T ξ b p := by
  constructor
  · intro d
    by_contra no
    cases e : p.2.val ξ with
    | none =>
      obtain ⟨s,l,m,_⟩ := put p.2 ξ (!b) e
      obtain ⟨r,u,v⟩ := d (p.1,s) ⟨le_rfl,l⟩
      have other : bit T ξ (!b) (p.1,s) := m
      have k := Option.some.inj ((bitDown _ _ _ _ u other).symm.trans v)
      cases b <;> contradiction
    | some a =>
      obtain ⟨r,u,v⟩ := d p le_rfl
      have h : bit T ξ a p := e
      have eq := Option.some.inj ((bitDown _ _ _ _ u h).symm.trans v)
      exact no (eq ▸ h)
  · exact fun d q l => ⟨q,le_rfl,bitDown _ _ _ _ l d⟩

theorem zeroVal (ξ : Bits) : sideVal T ξ false = (sideVal T ξ true)ᶜ := by
  apply Value.ext
  intro p
  rw [sideAt]
  constructor
  · intro h q l a
    exact Bool.false_ne_true (Option.some.inj ((bitDown _ _ _ _ l h).symm.trans
      ((sideAt T _ _ _).mp a)))
  · intro d
    cases e : p.2.val ξ with
    | none =>
      obtain ⟨s,l,m,_⟩ := put p.2 ξ true e
      exact (d (p.1,s) ⟨le_rfl,l⟩ ((sideAt T _ _ _).mpr m)).elim
    | some a =>
      cases a with
      | false => exact e
      | true => exact (d p le_rfl ((sideAt T _ _ _).mpr e)).elim

variable {n : ℕ}
open scoped Classical in
noncomputable def pathVal (i : Labels n) (k x : Index (ht n)) : Value (All T) :=
  if h : x ∈ (T n i).level k then Value.close (chosen T n i ⟨x,k,h⟩) else ⊥

theorem pathGen (i : Labels n) (k x : Index (ht n)) :
    Generated T (pathVal T i k x) := by
  unfold pathVal
  split
  · exact .node _ _ _
  · rw [← sSup_empty]
    exact .join (by simp)

theorem pathSide (i : Labels n) (k x : Index (ht n)) (p : All T)
    (h : (pathVal T i k x).atCond p) : bit T i.1.val i.2 p := by
  unfold pathVal at h
  split at h
  · apply (sideAt _ _ _ _).mp
    intro r l
    obtain ⟨s,m,u⟩ := h r l
    exact ⟨s,m,u.1⟩
  · exact False.elim h

noncomputable def stored : Fields → Value (All T)
  | .inl x => sideVal T x true
  | .inr ⟨_,i,k,x⟩ => ⨆ b : Bool, pathVal T (i,b) k x

theorem storedGen (j : Fields) : Generated T (stored T j) := by
  rcases j with x|⟨n,i,k,y⟩
  · exact .digit x true
  · apply Generated.join
    rintro _ ⟨b,rfl⟩
    exact pathGen _ _ _ _

theorem recoverNode (i : Labels n) (k x : Index (ht n)) :
    pathVal T i k x = sideVal T i.1.val i.2 ⊓ stored T (.inr ⟨n,i.1,k,x⟩) := by
  apply le_antisymm
  · exact le_inf (fun p h => (sideAt _ _ _ _).mpr (pathSide _ _ _ _ _ h))
      (le_iSup (fun b => pathVal T (i.1,b) k x) i.2)
  · intro p d
    have b := (sideAt _ _ _ _).mp d.1
    apply Value.regular
    intro q l
    obtain ⟨s,m,a,g⟩ := (Value.some_at (fun b => pathVal T (i.1,b) k x) _).mp d.2 q l
    have e := Option.some.inj ((pathSide _ _ _ _ _ g).symm.trans
      (bitDown _ _ _ _ (m.trans l) b))
    change a = i.2 at e
    subst a
    exact ⟨s,m,g⟩

theorem storedLeast {S : Set (Value (All T))}
    (bits : ∀ j, stored T j ∈ S)
    (neg : ∀ x ∈ S, xᶜ ∈ S) (join : ∀ R ⊆ S, sSup R ∈ S)
    {x : Value (All T)} (g : Generated T x) : x ∈ S := by
  have side (ξ : Bits) (b : Bool) : sideVal T ξ b ∈ S := by
    cases b with
    | true => exact bits (.inl ξ)
    | false => rw [zeroVal]; exact neg _ (bits (.inl ξ))
  apply least side _ neg join g
  intro n i a
  have m : pathVal T i a.height a.val ∈ S := by
    rw [recoverNode]
    have andClosed (x y : Value (All T)) (hx : x ∈ S) (hy : y ∈ S) : x ⊓ y ∈ S := by
      have h : xᶜ ⊔ yᶜ ∈ S := by
        rw [← sSup_pair]
        exact join _ (pair_subset (neg _ hx) (neg _ hy))
      simpa using neg _ h
    exact andClosed _ _ (side _ _) (bits _)
  simpa only [pathVal,dite_eq_left a.mem] using m

end SingularProduct
