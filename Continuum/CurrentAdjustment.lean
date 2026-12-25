import Continuum.AdjustedArithmetic

/-! # A two-step order with the current power set as target -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open BooleanTest Iteration.Final
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {m n : ℕ}

variable {i j : ℕ}

structure StageData (P : Type) [Preorder P] (i : ℕ) : Prop where
  small : #P ≤ width i
  preserved : ∀ j < i, Preserved P (height (j+1))
  collapsed : ∀ j ≤ i, ∀ I : Type, #I ≤ width j → Nonempty (Hits P (height j) I)
  arithmetic : ∀ j < i, Enumerates P (height j) (height (j+1))

abbrev BitsAt (P : Type) [Preorder P] (i : ℕ) := Index (height i) → Value P
abbrev Label (i : ℕ) := Set (Index (width i))

theorem name_count (s : StageData P i) : #(BitsAt P i) ≤ #(Label i) := by
  let code (x : BitsAt P i) := {a : Index (height i) × P | (x a.1).atCond a.2}
  have inj : Function.Injective code := by
    intro x y e
    exact funext fun j => Value.ext fun p => Set.ext_iff.mp e (j,p)
  apply (mk_le_of_injective inj).trans
  rw [mk_set,mk_set,show #(Index (width i)) = width i from mk_ord_toType _]
  exact power_le_power_left two_ne_zero
    (Iteration.ListName.prod (infinite _) ((mk_ord_toType _).le.trans (height_le _)) s.small)

variable (s : StageData P i)

def encode : BitsAt P i ↪ Label i := Classical.choice ((le_def _ _).mp (name_count s))

def decode (a : Label i) : BitsAt P i := Function.extend (encode s) id (fun _ _ => ⊥) a

@[simp] theorem decode_encode (x : BitsAt P i) : decode s (encode s x) = x :=
  (encode s).injective.extend_apply _ _ _

/-- Labels code all names over the prefix. Extension of a partial
function is tested by forced equality, even for different codes. -/
structure Step (s : StageData P i) where
  prev : P
  data : Adjust (width i)

namespace Step

def Rel (a b : Step s) : Prop :=
  a.prev ≤ b.prev ∧ ∀ k t, (k,t) ∈ b.data.graph →
    ∃ u, (k,u) ∈ a.data.graph ∧ ∀ j, Same a.prev (decode s u j) (decode s t j)

instance : Preorder (Step s) where
  le := Rel s
  le_refl a := ⟨le_rfl,fun _ t g => ⟨t,g,fun _ _ _ => Iff.rfl⟩⟩
  le_trans a b c e d := by
    refine ⟨e.1.trans d.1,fun k t g => ?_⟩
    obtain ⟨u,h,v⟩ := d.2 k t g
    obtain ⟨w,y,z⟩ := e.2 k u h
    exact ⟨w,y,fun j q l => (z j q l).trans (v j q (l.trans e.1))⟩

instance [Nonempty P] : Nonempty (Step s) := ⟨⟨Classical.choice ‹Nonempty P›,⊤⟩⟩

def prior : Projection (Step s) P where
  proj := prev
  mono _ _ h := h.1
  lift a p l := ⟨⟨p,a.data⟩,⟨l,fun _ t g => ⟨t,g,fun _ _ _ => Iff.rfl⟩⟩,le_rfl⟩



theorem lift (p : P) (a : Adjust (width i)) (b : Step s)
    (le : b ≤ ⟨p,a⟩) :
    ∃ c ≤ a, (⟨b.prev,c⟩ : Step s) ≤ b := by
  let D := {j ∈ b.data.graph | ∀ t, (j.1,t) ∉ a.graph}
  let G := a.graph ∪ D
  have sz : #G < Order.succ (width i) := (mk_union_le _ _).trans_lt
    (add_lt_of_lt (height_reg i).unct.le a.small
      ((mk_le_mk_of_subset (show D ⊆ b.data.graph from fun _ m => m.1)).trans_lt b.data.small))
  have fn : ∀ {k x y}, (k,x) ∈ G → (k,y) ∈ G → x = y := by
    rintro k x y (m|m) (h|h)
    · exact a.single m h
    · exact (h.2 x m).elim
    · exact (m.2 y h).elim
    · exact b.data.single m.1 h.1
  refine ⟨⟨G,sz,fn⟩,Set.subset_union_left,le_rfl,?_⟩
  intro k t g
  by_cases h : ∃ u, (k,u) ∈ a.graph
  · obtain ⟨u,e⟩ := h
    obtain ⟨w,m,d⟩ := le.2 k u e
    obtain rfl := b.data.single m g
    exact ⟨u,Or.inl e,fun j q l => (d j q l).symm⟩
  · exact ⟨t,Or.inr ⟨g,fun u v => h ⟨u,v⟩⟩,fun _ _ _ => Iff.rfl⟩

def present : Projection (P × Adjust (width i)) (Step s) where
  proj a := ⟨a.1,a.2⟩
  mono a b l := ⟨l.1,fun _ t g => ⟨t,l.2 g,fun _ _ _ => Iff.rfl⟩⟩
  lift a b l := by
    obtain ⟨c,k,e⟩ := lift s a.1 a.2 b l
    exact ⟨(b.prev,c),⟨l.1,k⟩,e⟩

theorem present_onto : Function.Surjective (present s).proj :=
  fun a => ⟨(a.prev,a.data),rfl⟩

theorem size : #(Step s) ≤ width (i+1) :=
  (mk_le_of_surjective (present_onto s)).trans (Iteration.ListName.prod (infinite _)
    (s.small.trans (increasing.monotone (Nat.le_succ i))) (factor_size i))

end Step

end Continuum.Preparation.Batch
end
