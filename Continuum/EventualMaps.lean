import Continuum.RelativeNames

/-! # Eventual readings after restricting the first-stage Boolean value -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName BooleanTest Preparation

variable {P R T : Type} [Preorder P] [Preorder R] [Preorder T]
    {π : Projection R P} {a : Value P}

structure EventualMaps (T R : Type) [Preorder T] [Preorder R] where
  read : Mu → Map T R
  eventual : ∀ r : R, ∃ t : Mu, ∀ i ≥ t, ∃ b, read i b = cone r

def onAll (e : Levels T R) : EventualMaps T R := ⟨e.read,e.eventual⟩

abbrev Region (π : Projection R P) (a : Value P) := {r // a.atCond (π.proj r)}

def forgetRegion (π : Projection R P) (a : Value P) : Projection (Region π a) R where
  proj := Subtype.val
  mono _ _ l := l
  lift r s l := ⟨⟨s,a.down (π.mono l) r.property⟩,l,le_rfl⟩

def alongMap (π : Projection R P) : Map P R where
  toFun := pull π
  map_sInf' S := by rw [sInf_eq_iInf',pull_meet,sInf_image,iInf_subtype]
  map_sSup' S := by rw [sSup_eq_iSup',pull_join,sSup_image,iSup_subtype]

theorem cone_region (r : Region π a) :
    pull (forgetRegion π a) (cone r.val) = cone r := by
  apply Value.ext
  intro t
  constructor
  · intro h s l
    obtain ⟨w,b,c⟩ := h s.val l
    exact ⟨⟨w,a.down (π.mono b) s.property⟩,b,c⟩
  · intro h s l
    obtain ⟨w,b,c⟩ := h ⟨s,a.down (π.mono l) t.property⟩ l
    exact ⟨w.val,b,c⟩

def restrictedMaps (π : Projection R P) (a : Value P) (e : Levels T R) :
    EventualMaps T (Region π a) where
  read i := (alongMap (forgetRegion π a)).comp (e.read i)
  eventual r := by
    obtain ⟨t,h⟩ := e.eventual r.val
    refine ⟨t,fun i l => ?_⟩
    obtain ⟨b,m⟩ := h i l
    exact ⟨b,(congrArg (pull (forgetRegion π a)) m).trans (cone_region r)⟩

theorem restricted_realize (e : Levels T R) (σ : Projection T P)
    (fix : ∀ γ p, e.read γ (pull σ (cone p)) = pull π (cone p))
    (i : Mu) (t : T) (r : Region π a) (l : σ.proj t ≤ π.proj r.val) :
    ∃ s, ((restrictedMaps π a e).read i (cone t)).atCond s := by
  obtain ⟨s,h⟩ := e.realize i t
  have u : cone t ≤ pull σ (cone (π.proj r.val)) :=
    le_cone.mpr fun _ d => ⟨_,le_rfl,d.trans l⟩
  have v := OrderHomClass.mono (e.read i) u s h
  rw [fix] at v
  have m : a.atCond (π.proj s) := (le_cone.mpr r.property) (π.proj s) v
  exact ⟨⟨s,m⟩,h⟩

end Continuum.Iteration.Prescribe
end
