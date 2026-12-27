import OmegaAD.Inflate

noncomputable section
namespace OmegaAD.CS.Fragment
open Continuum Set OmegaAD.Tree OmegaAD.Spec
variable {T : Ground} {a b d : I} (F : Fragment T d)

theorem full (h : nat 0 < d) (l : d < a) {H} (m : H ∈ F.family d) :
    Dispersed (inflate T d a H) := by
  intro s f
  obtain ⟨u,k,e⟩ := F.disperses d le_rfl H m _ (f.image (T.anc d a))
  obtain ⟨v,rfl⟩ := lift_word T h l u
  exact ⟨v,k,Word.back e⟩

theorem shaped (h : nat 0 < d) {H} (m : H ∈ F.fill a) {w} (u : w ∈ H) :
    w.n = F.dim ∧ w.Legal a ∧ Function.Injective w.node := by
  rcases le_or_gt a d with k|k
  · rw [F.early k] at m
    exact F.shape a k _ m _ u
  rw [F.late k] at m
  obtain ⟨V,v,rfl⟩ := m
  obtain ⟨e,_,g⟩ := F.shape d le_rfl V v (back T d a w) u
  exact ⟨e,positive_word (h.trans k) w,fun _ _ t => g (congrArg (T.anc d a) t)⟩

def extend (h : nat 0 < d) : Promise T where
  start := F.start
  dim := F.dim
  pos := F.pos
  family := F.fill
  blank a l := (F.early (l.le.trans F.le)).trans (F.blank a l)
  small := by
    intro a
    rcases le_or_gt a d with k|k
    · rw [F.early k]
      exact F.small a k
    rw [F.late k]
    exact (F.small d le_rfl).image _
  live := by
    intro a l
    rcases le_or_gt a d with k|k
    · rw [F.early k]
      exact F.live a l k
    rw [F.late k]
    exact (F.live d F.le le_rfl).image _
  disperses := by
    intro a H m
    rcases le_or_gt a d with k|k
    · rw [F.early k] at m
      exact F.disperses a k H m
    rw [F.late k] at m
    obtain ⟨V,w,rfl⟩ := m
    exact F.full h k w
  shape _ _ m _ u := F.shaped h m u
  coherent _ _ := F.projects h

theorem agree (h : nat 0 < d) (m : a ≤ d) :
    (F.extend h).family a = F.family a := F.early m

end OmegaAD.CS.Fragment
