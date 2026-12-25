import Continuum.ColumnComparison
import Continuum.ClosedPoints

/-! # Aligning the cuts of a new enumeration along a named club -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Set StationaryName
open SmallName.Compiled (Maps from_source onto compare_images image_iff)

variable {P : Type} [Preorder P] [Nonempty P] {p q : P} {ρ : Cardinal.{0}}
    {F : Obj P} {b : Table.Address ρ} {c : Name ρ P}

def aligned (e : Table.Enum b) (F : Obj P) (c : Name ρ P) : Name ρ P :=
  fun i => c i ⊓ Value.close (fun r => stable e F r i)

theorem aligned_iff (e : Table.Enum b) (i : Continuum.Index ρ) :
    (aligned e F c i).atCond p ↔ (c i).atCond p ∧ stable e F p i := by
  refine ⟨fun h => ⟨h.1,?_⟩,fun h =>
    ⟨h.1,fun q l => ⟨q,le_rfl,fun r k => h.2 r (k.trans l)⟩⟩⟩
  intro q l u v w
  obtain ⟨r,k,d⟩ := h.2 q l
  exact d r le_rfl _ _ (w.down k)

theorem align_above (reg : RegularHeight ρ) (cl : ClosurePoints ρ P)
    (e : Table.Enum b) (h : (enumeration b F).atCond p) (g : ClubAt c p) (i : Continuum.Index ρ) :
    ∃ q ≤ p, ∃ j > i, (aligned e F c j).atCond q := by
  let D := fun u v q => q ≤ p ∧ sends e F u v q
  let H (k : Option Bool) := match k with
    | none => nextHit c
    | some false => D
    | some true => fun u v => D v u
  have one : ∀ k u v w x y, H k u v x → H k u w y → Compatible x y → v = w := by
    rintro (_|(_|_))
    · exact hit_unique c
    · rintro u v w x y ⟨l,a⟩ ⟨_,b'⟩ ⟨t,d,k⟩
      exact e.injective (Subtype.ext (slot_eq
        (Compiled.single h (d.trans l) (a.down d) (b'.down k))))
    · rintro u v w x y ⟨l,a⟩ ⟨_,b'⟩ ⟨t,d,k⟩
      exact slot_eq (injective h (d.trans l) (a.down d) (b'.down k))
  obtain ⟨q,l,j,t,z⟩ := cl _ (mk_le_aleph0.trans_lt reg.unct) H one p i
  refine ⟨q,l,j,t,(aligned_iff ..).mpr ⟨closed_hit reg g l t (z none),?_⟩⟩
  intro r k u v w
  exact ⟨fun a => z (some false) u a v r k ⟨k.trans l,w⟩,
    fun a => z (some true) v a u r k ⟨k.trans l,w⟩⟩

theorem aligned_club (reg : RegularHeight ρ) (cl : ClosurePoints ρ P)
    (e : Table.Enum b) (h : (enumeration b F).atCond p) (g : ClubAt c p) :
    ClubAt (aligned e F c) p := by
  constructor
  · intro i
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,k,j,t,w⟩ := align_above reg cl e (Value.down _ l h) (g.down l) i
    exact ⟨r,k,⟨j,t.le⟩,w⟩
  · intro q l i ne app
    apply (aligned_iff ..).mpr
    constructor
    · refine g.2 q l i ((some_at ..).mpr ?_) (fun j t => (some_at ..).mpr ?_)
      · intro r k
        obtain ⟨s,d,u,m⟩ := (some_at ..).mp ne r k
        exact ⟨s,d,u,m.1⟩
      · intro r k
        obtain ⟨s,d,u,m⟩ := (some_at ..).mp (app j t) r k
        exact ⟨s,d,u,m.1⟩
    · intro r k u v a
      constructor
      · intro t
        obtain ⟨s,d,j,m⟩ := (some_at ..).mp (app u t) r k
        have y := ((aligned_iff ..).mp m).2 s le_rfl _ _ (a.down d)
        exact (y.mp j.property.1).trans j.property.2
      · intro t
        obtain ⟨s,d,j,m⟩ := (some_at ..).mp (app v t) r k
        have y := ((aligned_iff ..).mp m).2 s le_rfl _ _ (a.down d)
        exact (y.mpr j.property.1).trans j.property.2



omit [Nonempty P] in
theorem meetsGround (points : AllPoints P) : Tower.Eval.MeetsGround P := by
  intro ρ reg c p h C g
  let _ := Continuum.Index.nonempty reg.unct.le
  obtain ⟨q,l,i,_,m,n⟩ := meet_clubs reg (points _ reg) h (StationaryName.ground g p)
    (Classical.arbitrary _)
  exact ⟨q,l,i,n,m⟩

end Continuum.FiniteHeight.Values
end
