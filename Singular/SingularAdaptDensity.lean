import SingularAdaptLiterals
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt
open Continuum Value Cardinal Set Preparation Preparation.Batch BooleanTest
open Iteration.Prescribe (compose)
local notation "H₁" => Continuum.Index ℵ₁
local notation "Ix" => Continuum.Index
variable {P R I J S : Type} [Preorder P] [Preorder R] [Preorder S]
  {π : Projection R P} {p : P} {r : R} {θ ρ κ τ : Cardinal.{0}}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

local notation "height" => Continuum.Preparation.Batch.height

open Prescription (Layer)
open Board (times)

theorem denseProd (h : ℵ₀ ≤ τ) (d : DenseSize τ P) (sm : #R ≤ τ) :
    DenseSize τ (P × R) := by
  obtain ⟨U,u,c⟩ := d
  let f (x : U × R) := (x.1.val,x.2)
  refine ⟨range f,mk_range_le.trans (times h u sm),fun x => ?_⟩
  obtain ⟨p,m,l⟩ := c x.1
  exact ⟨_,mem_range_self ((⟨p,m⟩,x.2) : U × R),l,le_rfl⟩

theorem sourceDensity (h : width 2 ≤ κ) (j : #J ≤ 2 ^ κ) :
    DenseSize (2 ^ κ) (Source κ J) := by
  have i := (infinite 2).trans h
  have b := h.trans (cantor κ).le
  have g := i.trans (cantor κ).le
  exact denseProd g (denseProd g (treeSize (priorWidth.trans b) (expLe i) j)
    ((factor_size 1).trans b)) (adjustSize i)

theorem layerDensity (h : width 2 ≤ τ) (d : DenseSize τ P) : DenseSize τ (Layer P) := by
  have g := (infinite 2).trans h
  have w : #((Ix (height 1))ᵒᵈ) ≤ τ :=
    (mk_ord_toType _).le.trans ((height_le 1).trans (priorWidth.trans h))
  exact denseProd g (denseProd g d w) ((Arrays.size (Arrays.data_size 0)).trans h)

variable {L : Signal.Data I (Source κ J)}

theorem preDensity (h : width 2 ≤ κ) (i : #I ≤ 2 ^ κ) (j : #J ≤ 2 ^ κ) :
    DenseSize (2 ^ κ) (Layer (Board L)) := by
  have l := h.trans (cantor κ).le
  exact layerDensity l (boardDensity (priorWidth.trans l) (expLe ((infinite 2).trans h)).le
    i (sourceDensity h j))

end Singular.Signal.Adapt
end
