import Continuum.ColumnProjection

/-! # Named columns and strict separation at simultaneous closure points -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {i j n : ℕ}

open Iteration.Final (Same reads reads_iff)
open BooleanTest (lit)
variable {J : Type} {p q : P}

open BooleanTest StationaryName
variable {R : Type} [Preorder R] {π : Projection R P} {r : R}

open Set
variable {a : I} {b : J}


open FiniteHeight.Values (Jech615 RealizesRelation FoundedAt ExtensionalAt downSequence)
variable {E : Index κ → I → Value P} {u v w : Index κ}

variable [Nonempty P] [LinearOrder I] {g : Iio u → Obj P} {α β : Ordinal.{0}}


def column (E : Index κ → I → Value P) (u v : Index κ) :=
  Value.close (HasType E u (Index.rank v))

theorem column_total [WellFoundedLT I] (mc : Jech615) (pr : Preserved P κ)
    (bij : ∀ p, BijAt p E) (u : Index κ) (p : P) :
    (⨆ v, column E u v).atCond p := by
  apply (some_at ..).mpr
  intro q _
  obtain ⟨r,l,a,h⟩ := type_exists mc pr bij u q
  exact ⟨r,l,a,fun s d => ⟨s,le_rfl,h.down d⟩⟩

theorem column_agree {F : Index κ → I → Value P} (e : ∀ p, BijAt p E)
    (f : ∀ p, BijAt p F) (agree : ∀ x, Same p (imageBefore E u x) (imageBefore F u x))
    (a : (column E u v).atCond p) (b : (column F u w).atCond p) : v = w := by
  obtain ⟨q,l,h⟩ := a p le_rfl
  obtain ⟨s,k,g⟩ := b q l
  apply Index.rank_inj
  have sp := k.trans l
  exact le_antisymm
    (HasType.le e f strictMono_id (fun x r d => (agree x r (d.trans sp)).mp) (h.down k) g)
    (HasType.le f e strictMono_id (fun x r d => (agree x r (d.trans sp)).mpr) g (h.down k))

theorem column_unique (e : ∀ p, BijAt p E) (a : (column E u v).atCond p)
    (b : (column E u w).atCond p) : v = w :=
  column_agree e e (fun _ _ _ => Iff.rfl) a b

theorem column_pull [Nonempty R] (π : Projection R P) (E : Index κ → I → Value P)
    (u v : Index κ) : pull π (column E u v) ≤ column (moveEnum π E) u v := by
  intro r m s l
  obtain ⟨p,k,h⟩ := m (π.proj s) (π.mono l)
  obtain ⟨t,d,c⟩ := π.lift _ _ k
  exact ⟨t,d,(h.down c).lift π⟩

theorem strict_columns {E : Books κ μ P} {s : Set (Address κ μ)}
    (e : ∀ b p, BijAt p (E b)) (sep : SeparatedAt E s u p)
    {b c : Address κ μ} (hb : b ∈ s) (hc : c ∈ s) (lt : b < c)
    (x : (column (E b) u v).atCond p) (y : (column (E c) u w).atCond p) : v < w := by
  obtain ⟨q,l,a⟩ := x p le_rfl
  obtain ⟨r,k,d⟩ := y q l
  obtain ⟨m,h⟩ := sep b hb c hc lt
  have g : StrictMono (includeBelow lt) := fun _ _ z => z
  have rp := k.trans l
  exact Index.rank_lt_rank.mp (HasType.lt (e b) (e c) g
    (fun i t z => h i t (z.trans rp)) (y := ⟨b.val,lt⟩) (fun i => i.property)
    (Value.down _ rp m) (a.down k) d)

end Continuum.Preparation.Batch
end
