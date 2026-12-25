import Continuum.ClosedPoints
import Continuum.CurrentLevels

/-! # Reading names across a small initial product and a closed tail -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {m n : ℕ}

def read (f : X × Y ≃o P) (S : Set (I × X)) (i : I) : Value P :=
  Value.close fun p => (i,(f.symm p).1) ∈ S

theorem read_subset (reg : RegularHeight ρ) (cl : ShortClosed ρ Y)
    (sx : #X < ρ) (si : #I < ρ) (f : X × Y ≃o P) (a : I → Value P) (p : P) :
    ∃ q ≤ p, ∃ S : Set (I × X), ∀ i, Iteration.Final.Same q (read f S i) (a i) := by
  obtain ⟨⟨x,y⟩,rfl⟩ := f.surjective p
  let d (j : I × X) (z : Y) :=
    ∃ b ≤ j.2, (a j.1).atCond (f (b,z)) ∨ ((a j.1)ᶜ).atCond (f (b,z))
  have many (j z) (_ : z ≤ y) : ∃ t ≤ z, d j t := by
    obtain ⟨q,k,g⟩ := (a j.1).casesAt (f (j.2,z))
    obtain ⟨⟨b,t⟩,rfl⟩ := f.surjective q
    rw [map_le_map_iff] at k
    exact ⟨t,k.2,b,k.1,g⟩
  have down (j z t) (k : t ≤ z) (e : d j z) : d j t := by
    obtain ⟨b,l,h⟩ := e
    have b' : f (b,t) ≤ f (b,z) := f.monotone ⟨le_rfl,k⟩
    exact ⟨b,l,h.imp (Value.down _ b') (Value.down _ b')⟩
  have sz : #(I × X) < ρ := by
    simp only [mk_prod,lift_id]
    exact mul_lt_of_lt reg.unct.le si sx
  obtain ⟨t,k,h⟩ := together reg cl sz y d many down
  let S : Set (I × X) := {j | (a j.1).atCond (f (j.2,t))}
  refine ⟨f (x,t),f.monotone ⟨le_rfl,k⟩,S,fun i r l => ?_⟩
  constructor
  · intro g
    apply Value.regular
    intro s u
    obtain ⟨o,v,m⟩ := g s u
    obtain ⟨⟨b,c⟩,rfl⟩ := f.surjective o
    rw [OrderIso.symm_apply_apply] at m
    have ct := (f.le_iff_le.mp (v.trans (u.trans l))).2
    exact ⟨_,v,Value.down _ (f.monotone (show (b,c) ≤ (b,t) from ⟨le_rfl,ct⟩)) m⟩
  · intro g s u
    obtain ⟨⟨b,c⟩,rfl⟩ := f.surjective s
    obtain ⟨z,v,e⟩ := h (i,b)
    have a' := f.monotone (show (z,c) ≤ (b,c) from ⟨v,le_rfl⟩)
    have ct := (f.le_iff_le.mp (u.trans l)).2
    refine ⟨_,a',?_⟩
    simp only [OrderIso.symm_apply_apply]
    exact e.resolve_right fun no => no (f (z,c)) (f.monotone ⟨le_rfl,ct⟩)
      (Value.down _ (a'.trans u) g)



theorem preserve (reg : RegularHeight ρ) (cl : ShortClosed ρ Y)
    (sx : #X < ρ) (f : X × Y ≃o P) : Preserved P ρ := by
  intro α lt p a total single onto
  obtain ⟨⟨x,y⟩,rfl⟩ := f.surjective p
  let J := α.ToType × Set.Iic x
  let d (j : J) (z : Y) := ∃ b ≤ j.2.val, ∃ k, (a j.1 k).atCond (f (b,z))
  have many (j z) (l : z ≤ y) : ∃ t ≤ z, d j t := by
    obtain ⟨r,k,i,g⟩ := (some_at ..).mp (total j.1)
      (f (j.2.val,z)) (f.monotone ⟨j.2.property,l⟩)
    obtain ⟨⟨b,t⟩,rfl⟩ := f.surjective r
    rw [map_le_map_iff] at k
    exact ⟨t,k.2,b,k.1,i,g⟩
  have down (j z t) (k : t ≤ z) (e : d j z) : d j t := by
    obtain ⟨b,l,i,h⟩ := e
    exact ⟨b,l,i,Value.down _ (f.monotone (show (b,t) ≤ (b,z) from ⟨le_rfl,k⟩)) h⟩
  have sz : #J < ρ := by
    simp only [J,mk_prod,lift_id,mk_toType]
    exact mul_lt_of_lt reg.unct.le (lt_ord.mp lt) ((mk_set_le _).trans_lt sx)
  obtain ⟨t,k,h⟩ := together reg cl sz y d many down
  choose b le g hit using h
  have surj : Function.Surjective g := by
    intro i
    obtain ⟨r,u,j,v⟩ := (some_at ..).mp (onto i) (f (x,t)) (f.monotone ⟨le_rfl,k⟩)
    obtain ⟨⟨w,z⟩,rfl⟩ := f.surjective r
    rw [map_le_map_iff] at u
    let o : J := (j,⟨w,u.1⟩)
    exact ⟨o,single (f (b o,z)) (f.monotone ⟨(le o).trans u.1,u.2.trans k⟩)
      j _ _ (Value.down _ (f.monotone (show (b o,z) ≤ (b o,t) from ⟨le_rfl,u.2⟩)) (hit o))
      (Value.down _ (f.monotone (show (b o,z) ≤ (w,z) from ⟨le o,le_rfl⟩)) v)⟩
  exact sz.not_ge ((mk_ord_toType _).ge.trans (mk_le_of_surjective surj))

end Continuum.Preparation.Batch
end
