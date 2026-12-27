import SingularCondition
noncomputable section
namespace Singular.Recipe
open Continuum Language Godel Cardinal
variable {A r s c x y U D F : Z}

theorem childRank (e : pr s c ∈ r) : s.rank < r.rank :=
  (ZFSet.rank_lt_of_mem (show s ∈ ({s} : Z) by simp)).trans
    ((ZFSet.rank_lt_of_mem (show ({s} : Z) ∈ pr s c by simp [pr,ZFSet.pair])).trans
      (ZFSet.rank_lt_of_mem e))

abbrev Live (A r : Z) := {i : Height.Idx r //
  ∃ s c, (Height.enum r i).val = pr s c ∧ Active A c}
def child (i : Live A r) := i.property.choose

theorem edge (i : Live A r) : ∃ c, pr (child i) c ∈ r ∧ Active A c := by
  obtain ⟨b,e,h⟩ := i.property.choose_spec
  exact ⟨b,e ▸ (Height.enum r i.val).property,h⟩

theorem rankWF : WellFounded (fun a b : Z => a.rank < b.rank) :=
  InvImage.wf ZFSet.rank wellFounded_lt

def value (A : Z) : Z → Z :=
  rankWF.fix (C := fun _ : Z => Z) fun r g =>
    ZFSet.range fun i : Live A r => g (child i) (childRank (edge i).choose_spec.1)

theorem value_eq (A r : Z) :
    value A r = ZFSet.range fun i : Live A r => value A (child i) :=
  WellFounded.fix_eq _ _ _

theorem value_mem : y ∈ value A r ↔
    ∃ s c, pr s c ∈ r ∧ Active A c ∧ value A s = y := by
  rw [value_eq,ZFSet.mem_range]
  constructor
  · rintro ⟨i,e⟩
    obtain ⟨b,m,h⟩ := edge i
    exact ⟨_,b,m,h,e⟩
  · rintro ⟨s,c,m,h,rfl⟩
    obtain ⟨i,e⟩ := (Height.enum r).surjective ⟨pr s c,m⟩
    have eq : (Height.enum r i).val = pr s c := congrArg Subtype.val e
    let j : Live A r := ⟨i,s,c,eq,h⟩
    obtain ⟨b,k,_⟩ := j.property.choose_spec
    exact ⟨j,congrArg _ (ZFSet.pair_inj.mp (k.symm.trans eq)).1⟩

theorem valueSmall (A r : Z) (h : Inside r) : Inside (value A r) := by
  induction r using rankWF.induction with
  | h r ih =>
    rw [value_eq]
    apply smallRange _ ((mk_le_of_injective Subtype.val_injective).trans h.self)
    intro i
    obtain ⟨b,m,_⟩ := edge i
    exact ih _ (childRank m) (((h.mem m).mem (show ({child i} : Z) ∈ pr (child i) b by
      simp [pr,ZFSet.pair])).mem (by simp))

def Match (U A D F r x : Z) :=
  (∀ s ∈ U, ∀ c ∈ U, pr s c ∈ r → Active A c → ∃ y ∈ x, y ∈ D ∧ pr s y ∈ F) ∧
  (∀ y ∈ x, y ∈ D ∧ ∃ s ∈ U, ∃ c ∈ U, pr s c ∈ r ∧ Active A c ∧ pr s y ∈ F)

structure Eval (A r x U D F : Z) : Prop where
  trans : U.IsTransitive
  root : r ∈ U
  output : x ∈ D
  hit : pr r x ∈ F
  all : ∀ s ∈ U, ∀ y ∈ D, pr s y ∈ F → Match U A D F s y

theorem unique (e : Eval A r x U D F) : value A r = x := by
  induction r using rankWF.induction generalizing x with
  | h r ih =>
    obtain ⟨l,b⟩ := e.all r e.root x e.output e.hit
    apply ZFSet.ext
    intro y
    rw [value_mem]
    constructor
    · rintro ⟨s,c,m,a,rfl⟩
      obtain ⟨t,d⟩ := fields e.trans (e.trans _ e.root m)
      obtain ⟨z,u,v,w⟩ := l _ t _ d m a
      rw [ih s (childRank m) (show Eval A s z U D F from ⟨e.trans,t,v,w,e.all⟩)]
      exact u
    · intro m
      obtain ⟨v,s,t,c,_,j,a,w⟩ := b _ m
      exact ⟨s,c,j,a,ih s (childRank j) ⟨e.trans,t,v,w,e.all⟩⟩

def values (A U : Z) := ZFSet.range fun i : ↥U => value A i.val
def links (A U : Z) := ZFSet.range fun i : ↥U => pr i.val (value A i.val)

theorem evalExists (A r : Z) : ∃ U D F, Eval A r (value A r) U D F := by
  obtain ⟨U,h,m⟩ := largeHouse r
  have tr : U.IsTransitive := fun _ a _ b => h.down a b
  have out (s : Z) (b : s ∈ U) : value A s ∈ values A U :=
    ZFSet.mem_range.mpr ⟨⟨s,b⟩,rfl⟩
  have link (s : Z) (b : s ∈ U) : pr s (value A s) ∈ links A U :=
    ZFSet.mem_range.mpr ⟨⟨s,b⟩,rfl⟩
  refine ⟨U,_,_,tr,m,out _ m,link _ m,?_⟩
  intro t b y _ k
  obtain ⟨i,d⟩ := ZFSet.mem_range.mp k
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp d
  constructor
  · intro s a c _ j u
    exact ⟨_,value_mem.mpr ⟨s,c,j,u,rfl⟩,out _ a,link _ a⟩
  · intro z a
    obtain ⟨s,c,j,u,rfl⟩ := value_mem.mp a
    obtain ⟨l,w⟩ := fields tr (h.down b j)
    exact ⟨out _ l,s,l,c,w,j,u,link _ l⟩

end Singular.Recipe
end
