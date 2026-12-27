import OmegaAD.NoSequences
import Neutral.Traces

/-! No new reals plus properness implies no new countable
sequences of arbitrary ground objects. The traces can come from
an auxiliary sort for properness, independently of the chain bound. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Cardinal Value Set Neutral.Adjust
variable {P : Type} [Preorder P]

theorem quiet (tr : Neutral.Local.Traces P) (nn : Decides P ℵ₁) : Quiet P := by
  intro X s Y f p full
  let _ : Countable X := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp s)
  let D (i : X) := {r : P | (∃ y, (f i y).atCond r) ∨ ¬Compatible r p}
  have dense (i) (r : P) : ∃ q ≤ r, q ∈ D i := by
    by_cases k : Compatible r p
    · obtain ⟨z,l,b⟩ := k
      obtain ⟨q,e,w⟩ := (some_at ..).mp (full i) z b
      exact ⟨q,e.trans l,Or.inl w⟩
    exact ⟨r,le_rfl,Or.inr k⟩
  obtain ⟨q,e,t,a,b⟩ := tr X inferInstance D dense p
  let _ := a.to_subtype
  let Key := {j : X × t // ∃ y, (f j.1 y).atCond j.2.val}
  let y (j : Key) := j.property.choose
  obtain ⟨r,l,S,g⟩ := nn Key (mk_le_aleph0.trans_lt aleph0_lt_aleph_one)
    (fun j => f j.val.1 (y j)) q
  have each (i) : ∃ v, (f i v).atCond r := by
    obtain ⟨d,k,m,z,u,w⟩ := b i r l
    let j : Key := ⟨(i,⟨d,k⟩),m.resolve_right fun h => h ⟨z,w,u.trans (l.trans e)⟩⟩
    exact ⟨y j,(g j r le_rfl).mpr ((g j z u).mp
      (Value.down _ w (show (f i (y j)).atCond d from j.property.choose_spec)))⟩
  choose v hv using each
  exact ⟨r,l.trans e,v,hv⟩

theorem proper_quiet (pr : Moore.PhiTree.Proper P) (nn : Decides P ℵ₁) : Quiet P :=
  quiet (Neutral.Local.of_proper pr) nn

end OmegaAD.CS
