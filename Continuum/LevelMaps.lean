module

public import Continuum.AbsoluteCodes

/-! # Reading arbitrary names from eventual Boolean readings of individual conditions -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest
open SmallName Value Set Test

variable {P : Type} [Preorder P] {V : Type}

variable {S : Type} [Preorder S]

structure Levels (S P : Type) [Preorder S] [Preorder P] where
  read : Mu → Map S P
  faithful : ∀ i, Function.Injective (read i)
  eventual : ∀ p : P, ∃ t : Mu, ∀ i ≥ t, ∃ b, read i b = cone p

namespace Levels
open Cardinal
variable (e : Levels S P)

theorem small_event (ccc : CCC P) (x : Value P) :
    ∃ t : Mu, ∀ i ≥ t, ∃ b, e.read i b = x := by
  obtain ⟨a,sub,anti,pred⟩ := antichain {p | x.atCond p}
  have eq : (⨆ p : a, cone p.val) = x := by
    apply le_antisymm (iSup_le fun p => le_cone.mpr (sub p.property))
    intro p hp
    apply (some_at ..).mpr
    intro q qp
    obtain ⟨r,hr,u,uq,ur⟩ := pred q (x.down qp hp)
    exact ⟨u,uq,⟨r,hr⟩,fun v vu => ⟨v,le_rfl,vu.trans ur⟩⟩
  let _ := (ccc a anti).to_subtype
  choose d enough using fun p : a => e.eventual p.val
  obtain ⟨t,bound⟩ := bound_mu (countable_range d)
  refine ⟨t,?_⟩
  intro i it
  choose b hb using fun p : a => enough p i ((bound _ (mem_range_self p)).le.trans it)
  exact ⟨⨆ p, b p,by rw [map_iSup]; simp only [hb,eq]⟩

theorem real (ccc : CCC P) (x : Real P) :
    ∃ t : Mu, ∀ i ≥ t, ∃ y : Real S, Map.real (e.read i) y = x := by
  choose d enough using fun p : ℕ × ℕ => e.small_event ccc (x p.1 p.2)
  obtain ⟨t,bound⟩ := bound_mu (countable_range d)
  refine ⟨t,?_⟩
  intro i it
  choose b hb using fun p => enough p i ((bound _ (mem_range_self p)).le.trans it)
  exact ⟨fun m k => b (m,k),funext fun m => funext fun k => hb (m,k)⟩

theorem condition (p : P) :
    ∃ t : Mu, ∀ i ≥ t, ∃ q : S, e.read i (cone q) ≤ cone p := by
  obtain ⟨t,h⟩ := e.eventual p
  refine ⟨t,?_⟩
  intro i it
  obtain ⟨b,hb⟩ := h i it
  obtain ⟨q,hq⟩ := Map.reduction (e.read i) p
  exact ⟨q,(OrderHomClass.mono (e.read i) (le_cone.mpr
    (hq b (by rw [hb]; exact le_cone.mp le_rfl)))).trans_eq hb⟩

theorem realize (i : Mu) (q : S) : ∃ p, (e.read i (cone q)).atCond p := by
  by_contra! no
  have eq : e.read i (cone q) = e.read i ⊥ := by
    rw [map_bot]
    exact Value.ext fun p => iff_of_false (no p) id
  have h : (cone q).atCond q := le_cone.mp le_rfl
  rw [e.faithful i eq] at h
  exact h

theorem thin {I : Type} (big : ℵ₁ < #I) (d : I → Mu) :
    ∃ (J : Type) (f : J ↪ I) (t : Mu), ℵ₁ < #J ∧ ∀ j, d (f j) = t := by
  obtain ⟨a,_,large,same⟩ := Delta.thin aleph0_lt_aleph_one.le univ (by rwa [mk_univ])
    d (mk_ord_toType _).le
  have ha : a.Nonempty := by
    by_contra! h
    simp [h] at large
  obtain ⟨i,hi⟩ := ha
  exact ⟨a,Function.Embedding.subtype _,d i,large,fun j => same _ j.property _ hi⟩

theorem sequence (ccc : CCC P) (x : Kappa → Real P) :
    ∃ (I : Type) (f : I ↪ Kappa) (t : Mu), ℵ₁ < #I ∧
      ∃ y : I → Real S, ∀ i, Map.real (e.read t) (y i) = x (f i) := by
  have big : ℵ₁ < #Kappa := by
    rw [show #Kappa = ℵ_ 2 from mk_ord_toType _]
    exact aleph_lt_aleph.mpr (by simp)
  choose d enough using fun a => e.real ccc (x a)
  obtain ⟨I,f,t,sz,same⟩ := thin big d
  choose y hy using fun i => enough (f i) t (same i).le
  exact ⟨I,f,t,sz,y,hy⟩

end Levels

end Continuum.BooleanTest
end
