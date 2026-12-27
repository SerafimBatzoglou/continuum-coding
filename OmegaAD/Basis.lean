import OmegaAD.Retain

noncomputable section
namespace OmegaAD.Spec.Sample
open Continuum Cardinal OmegaAD.Selection OmegaAD.Tree Set
variable {R : Type} [Preorder R] {T : Ground} {r s : R} {a b μ : I}
    {D : Sample T R} {v : Word ℕ}

structure Basis (D : Sample T R) (μ : I) (v : Word ℕ) : Prop where
  pos : 0 < v.n
  inj : Function.Injective v.node
  base : ∀ i, D.cut μ i = v

namespace Basis
variable (h : Basis D μ v)
include h

theorem cutback (l : μ ≤ a) {w} (m : w ∈ D.seen a s) :
    Word.map (T.anc μ a) w = v ∧ w.Legal a := by
  obtain ⟨i,k,_,rfl⟩ := m _ le_rfl a
  exact ⟨(Word.project l k.le (D.legal i)).trans (h.base i),
    fun j => T.legal k.le (D.legal i j)⟩

theorem shape (l : μ ≤ b) {H} (m : H ∈ D.family b r a) {w} (u : w ∈ H) :
    w.n = v.n ∧ w.Legal a ∧ Function.Injective w.node := by
  obtain ⟨k,s,_,_,rfl⟩ := m
  obtain ⟨e,t⟩ := h.cutback (l.trans k) u
  have j := h.inj
  rw [← e] at j
  exact ⟨(congrArg Word.n e : (Word.map (T.anc μ a) w).n = v.n),t,fun _ _ g => j (congrArg (T.anc μ a) g)⟩

def promise (h : Basis D μ v) (u : Aux T R) (l : μ < b) (d : D.Disperses b r) :
    Promise T where
  start := b
  dim := v.n
  pos := h.pos
  family := D.family b r
  blank _ k := eq_empty_of_forall_notMem fun _ m => k.not_ge m.1
  small := D.small u.cc b r
  live := by
    intro a g
    obtain ⟨s,x,y⟩ := D.decide u.joint a r
    exact ⟨_,g,s,x,y,rfl⟩
  disperses := d
  shape _ _ m _ t := h.shape l.le m t
  coherent _ _ := D.coherent u.joint b r

theorem obtain_promise (u : Aux T R) (high : ∀ a, ∃ i, a < D.level i) :
    ∃ b > μ, ∃ r, D.Disperses b r :=
  D.disperse u (fun i => (congrArg Word.n (h.base i) : (D.cut μ i).n = v.n)) high μ

theorem common {p : Cond T} (hp : p.ht = μ) (u : Aux T R) (l : μ < b)
    (d : D.Disperses b r) : Common p (h.promise u l d) v := by
  rintro _ ⟨_,s,_,_,rfl⟩ w m
  rw [hp]
  exact (h.cutback l.le m).1

end Basis
end OmegaAD.Spec.Sample
