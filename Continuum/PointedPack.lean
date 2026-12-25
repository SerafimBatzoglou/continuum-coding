import Continuum.PointedMaps

/-! # Collecting a collapse range and its graph in the hereditary universe -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and bij imageLt agree)
open Iteration.Final (reads Same reads_iff)
open BooleanTest (lit)
open Pointed (origin pairs)
open Template.Boolean (rowCert powerDomain topSet smallDomain)
variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α : Type} {p q : P}
variable {Γ : Type 1} {C : Context m Γ} {a b d : Γ → V m}
    {v : C.Slot → Obj P} {x y z r s : Obj P}

variable {f : Obj P} {g h : Points m → Obj P} {i j : Points m}

variable {R : Points m → Points m → Value P}

theorem RealizesRelation.small (u : RealizesRelation p R g) (cap : Collects (base m) P)
    (i : Points m) : dense p fun r => ∃ a : Candidates (base m) P, (g i =ᴮ a.val).atCond r := by
  obtain ⟨f,h⟩ := family_cover g (show #(Points m) ≤ base m by rw [mk_ord_toType]) p
  exact Template.Boolean.read_cover cap u.tr h (family_entry g i p)

theorem RealizesRelation.pack (u : RealizesRelation p R g) (cap : Collects (base m) P) :
    dense p fun r => ∃ z f : Candidates (base m) P, OnGraph r g z.val f.val := by
  intro q d
  let s := fun i => {r : P | ∃ a : Candidates (base m) P, (g i =ᴮ a.val).atCond r}
  obtain ⟨r,b,t,sub,size,pred⟩ := cap.select (Tower.inf m)
    (show #(Points m) ≤ base m by rw [mk_ord_toType]) s q
  let T := Σ i, ↥(t i)
  let c := fun j : T => j.2.val
  choose a e using fun j : T => (show ∃ w : Candidates (base m) P, (g j.1 =ᴮ w.val).atCond (c j)
    from sub _ j.2.property)
  let Z : Obj P := .mk T (fun j => (a j).val) (fun j => cone (c j))
  let F : Obj P := .mk T (fun j => bSet.pair (pointAt P j.1) (a j).val) (fun j => cone (c j))
  have sz : Packed (base m) Z := Packed.of_members (Tower.inf m) size (fun j => (a j).property)
  have sf : Packed (base m) F := Packed.of_members (Tower.inf m) size (fun j =>
    Packed.pair (Tower.inf m) (packed_point le_rfl j.1) (a j).property)
  have cover (i : Points m) (v : P) (l : v ≤ r) : ∃ w ≤ v, ∃ j : T, j.1 = i ∧ w ≤ c j := by
    obtain ⟨k,h,x,m⟩ := u.small cap i v (l.trans (b.trans d))
    obtain ⟨y,z,w,o,f⟩ := pred i k (h.trans l) ⟨x,m⟩
    exact ⟨w,o.trans h,⟨i,y,z⟩,rfl,f⟩
  refine ⟨r,b,⟨Z,sz⟩,⟨F,sf⟩,?_,?_,?_⟩
  · intro i
    apply (raw_member ..).mpr
    intro v l
    obtain ⟨w,o,j,rfl,h⟩ := cover i v l
    exact ⟨w,o,j,fun _ k => ⟨_,le_rfl,k.trans h⟩,Value.down _ h (e j)⟩
  · intro x v _ h w l
    obtain ⟨y,o,j,k,b⟩ := (raw_member ..).mp h w l
    obtain ⟨a',d',k'⟩ := k y le_rfl
    exact ⟨a',d'.trans o,j.1,eq_trans (Value.down _ d' b) (eq_flip (Value.down _ k' (e j)))⟩
  · intro i x v l _
    constructor
    · intro h
      apply Value.regular
      intro w k
      obtain ⟨y,o,j,h',a'⟩ := (raw_member ..).mp h w k
      obtain ⟨z,d',k'⟩ := h' y le_rfl
      obtain ⟨a₁,a₂⟩ := SmallName.pair_eq a'
      obtain rfl : i = j.1 := slot_eq a₁
      exact ⟨z,d'.trans o,eq_trans (Value.down _ d' a₂) (eq_flip (Value.down _ k' (e j)))⟩
    · intro h
      apply (raw_member ..).mpr
      intro w k
      obtain ⟨y,o,j,rfl,h'⟩ := cover i w (k.trans l)
      exact ⟨y,o,j,fun _ g => ⟨_,le_rfl,g.trans h'⟩,pair_of_eq (eq_refl _ _)
        (eq_trans (Value.down _ (o.trans k) h) (Value.down _ h' (e j)))⟩

end Continuum.FiniteHeight.Values
end
