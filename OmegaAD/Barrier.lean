import OmegaAD.Basis

/-! The bad tuples cannot occur unboundedly, even at varying
auxiliary conditions. No auxiliary generic or model lifting is used. -/
noncomputable section
namespace OmegaAD.Spec
open Continuum OmegaAD.Tree Set
variable {R : Type} [Preorder R] {T : Ground}

structure Request (T : Ground) (R : Type) [Preorder R] where
  hit : Cond T → R → Prop
  dense : ∀ p r, ∃ q ≤ p, ∃ s ≤ r, hit q s
  side : ∀ {q r s}, s ≤ r → hit q r → hit q s

namespace Request
variable (U : Request T R) {p : Cond T} {v : Word ℕ}

def Good (p : Cond T) (a : I) (w : Word ℕ) (r : R) :=
  ∃ q ≤ p, q.ht ≤ a ∧ w.Above (q.value a) ∧ U.hit q r

theorem barrier (u : Aux T R) (pos : 0 < v.n) (inj : Function.Injective v.node)
    (h : v.Above (p.pay p.ht)) :
    ∃ γ, ∀ a > γ, ∀ w : Word ℕ, w.Legal a → Word.map (T.anc p.ht a) w = v →
      ∀ r : R, ∃ s ≤ r, U.Good p a w s := by
  by_contra! bad
  choose a late w legal base r fail using bad
  let D : Sample T R := ⟨I,a,w,r,legal⟩
  have e : D.Basis p.ht v := ⟨pos,inj,base⟩
  obtain ⟨b,l,z,d⟩ := e.obtain_promise u (fun i => ⟨i,late i⟩)
  let Γ := e.promise u l d
  obtain ⟨q,k,t,m⟩ := adjoin (Γ := Γ) l h (e.common rfl u l d)
  obtain ⟨x,f,y,g,hx⟩ := U.dense q z
  have member : Γ ∈ x.book := f.sub (m.symm ▸ mem_insert _ _)
  obtain ⟨s,j,dec⟩ := D.decide u.joint x.ht y
  have mem : D.seen x.ht s ∈ Γ.family x.ht :=
    ⟨x.early _ member,s,j.trans g,dec,rfl⟩
  obtain ⟨v',hv,_,limit⟩ := x.honors Γ member _ mem ∅ finite_empty
  obtain ⟨i,hi,⟨s',e',f'⟩,rfl⟩ := hv _ le_rfl x.ht
  exact fail i s' f' ⟨x,f.trans k,hi.le,limit,U.side (e'.trans j) hx⟩

end Request
end OmegaAD.Spec
