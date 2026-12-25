module

public import Continuum.FinitePreparation
public import Continuum.UnifiedConsequences

/-! # Interpreting the last assertion of the finite construction -/

@[expose] public section
noncomputable section
namespace Continuum.Preparation
open Cardinal Set LevelTree FiniteHeight Language Limits
open FiniteHeight.Unified

variable {m : ℕ}

theorem Obstruction.read (h : Obstruction Unit) : ¬ MA₂ := by
  obtain ⟨L,_,_,cc,size,dense,none⟩ := h
  intro ma
  obtain ⟨g,_,dir,_,meet⟩ := ma (Q L)
    (ChainCondition.ccc_iff.mp ((preserved_truth regular_mu).mp cc)) Task size (demand L) dense
  apply none () (fun a => Value.const _ (a ∈ g))
  constructor
  · intro q _ a b ha hb
    obtain ⟨c,hc,l,r⟩ := dir a ha b hb
    exact ⟨q,le_rfl,c,l,r,hc⟩
  · intro q _ t
    obtain ⟨c,hc,u⟩ := meet t
    exact ⟨q,le_rfl,c,u,hc⟩

theorem endpoint (h : 3 ≤ m+2) (z : Stage.finish.law m Unit) :
    (sigma (m+2) h).holds (Rel (Height.At (base (m+2)))) ∧
    (∀ j < m+2, 2 ^ base j = base (m+2)) ∧
    IsWellOrder (V (m+1)) (before h) ∧ ¬ MA₂ := by
  have sat := (Tower.Eval.Truth.sigma_iff h).mpr z.2.1
  exact ⟨sat,plateau _ h sat,local_wellOrder h sat,Obstruction.read z.2.2⟩

theorem all_heights (rules : Fact3) (club : StationaryName.Jech113a)
    (n : ℕ) (h : 3 ≤ n) :
    Schedule (n-2) n (3*(n-2)+4) (.adjust 0) .finish ∧
    (GCH → (Stage.adjust n).law (n-2) Unit ∧
      Schedule (n-2) 0 (3*(n-2)+4) (.adjust n) .finish) ∧
    (Stage.finish.law (n-2) Unit →
      (sigma n h).holds (Rel (Height.At (base n))) ∧
      (∀ j < n, 2 ^ base j = base n) ∧ ¬ MA₂) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  refine ⟨(arbitrary_ground rules club h).2,fun g => from_L rules club g h,fun z => ?_⟩
  obtain ⟨s,p,_,ma⟩ := endpoint h z
  exact ⟨s,p,ma⟩

end Continuum.Preparation
end
