import Continuum.RaisedPointedMaps

/-! # Collecting a collapse range and its graph in the hereditary universe -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Preparation
open Batch (width height_le infinite height_infinite)
open Values (pointAt at_rank image_value bij_value extFailure downSequence defect Presents RealizesRelation Separated edges)
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and bij imageLt agree)
open Iteration.Final (reads Same reads_iff)
open BooleanTest (lit)


variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α : Type} {p q : P}
variable {Γ : Type 1} {C : Context m Γ} {a b d : Γ → V m}
    {v : C.Slot → Obj P} {x y z r s : Obj P}

variable {f : Obj P} {g h : NodeAt m → Obj P} {i j : NodeAt m}

variable {R : NodeAt m → NodeAt m → Value P}

theorem small_relation (u : RealizesRelation p R g) (cap : CollectsAt (width m) P)
    (i : NodeAt m) : dense p fun r => ∃ a : Candidates (width m) P, (g i =ᴮ a.val).atCond r := by
  obtain ⟨f,h⟩ := family_cover g ((mk_ord_toType _).le.trans (height_le m)) p
  have t : (g i ∈ᴮ domain (width m) P).atCond p := by
    apply domain_at (infinite _) cap
    intro q l
    exact ⟨q,le_rfl,family g,f,family_entry g i q,
      (transitive_iff ..).mp (Value.down _ l ((transitive_iff ..).mpr u.tr)),
      (cover_iff ..).mp (Value.down _ l ((cover_iff ..).mpr h))⟩
  intro q l
  obtain ⟨r,k,w,s,e⟩ := small_local (infinite _) t q l
  exact ⟨r,k,⟨w,s⟩,e⟩

theorem pack_relation (u : RealizesRelation p R g) (cap : CollectsAt (width m) P) :
    dense p fun r => ∃ z f : Candidates (width m) P, OnCollapseGraph r g z.val f.val := by
  intro q d
  let s := fun i => {r : P | ∃ a : Candidates (width m) P, (g i =ᴮ a.val).atCond r}
  obtain ⟨r,b,t,sub,size,pred⟩ := cap.select (infinite m)
    ((mk_ord_toType _).le.trans (height_le m)) s q
  let T := Σ i, ↥(t i)
  let c := fun j : T => j.2.val
  choose a e using fun j : T => (show ∃ w : Candidates (width m) P, (g j.1 =ᴮ w.val).atCond (c j)
    from sub _ j.2.property)
  let Z : Obj P := .mk T (fun j => (a j).val) (fun j => cone (c j))
  let F : Obj P := .mk T (fun j => bSet.pair (pointAt P j.1) (a j).val) (fun j => cone (c j))
  have sz : Packed (width m) Z := Packed.of_members (infinite m) size (fun j => (a j).property)
  have sf : Packed (width m) F := Packed.of_members (infinite m) size (fun j =>
    Packed.pair (infinite m) (packed_point (height_le m) j.1) (a j).property)
  have cover (i : NodeAt m) (v : P) (l : v ≤ r) : ∃ w ≤ v, ∃ j : T, j.1 = i ∧ w ≤ c j := by
    obtain ⟨k,h,x,m⟩ := small_relation u cap i v (l.trans (b.trans d))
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

end Continuum.FiniteHeight.Raised
end
