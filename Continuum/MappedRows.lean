module

public import Continuum.AbsoluteCodes

/-! # Lifting the chosen rows through the coloring level -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest
open SmallName Value Set Test

variable {P : Type} [Preorder P] {V : Type}

open Exclusion Tags
variable {A I S : Type} [Preorder S] {j : Mu} {d : I → Mu × Mu} {q : I → S}
  {L : Triples I} {p : P}

theorem CopyAt.embed {pat : Triples A} {edge : Kappa → Kappa → Kappa → Value P}
    {color : Kappa → Mu → Value P} (f : I ↪ Kappa)
    (h : CopyAt pat (fun a b w => edge (f a) (f b) (f w)) (color ∘ f) p) :
    CopyAt pat edge color p := by
  classical
  obtain ⟨v,g,t,agree,inj,hits⟩ := h
  let u (a : A) (k : Kappa) : Value P :=
    if e : ∃ i, f i = k then g a e.choose else ⊥
  have eq (a : A) (i : I) : u a (f i) = g a i := by
    have hi : ∃ j, f j = f i := ⟨i,rfl⟩
    simp only [u,dite_eq_left hi,f.injective hi.choose_spec]
  have back {a : A} {k : Kappa} {r : P} (hk : (u a k).atCond r) :
      ∃ i, f i = k ∧ (g a i).atCond r := by
    unfold u at hk
    split at hk
    · rename_i e
      exact ⟨_,e.choose_spec,hk⟩
    · exact False.elim hk
  refine ⟨v,u,?_,?_,?_,?_⟩
  · intro a
    apply (some_at ..).mpr
    intro r rp
    obtain ⟨s,sr,i,hi⟩ := (some_at ..).mp (t a) r rp
    exact ⟨s,sr,f i,by rwa [eq]⟩
  · intro a k r rp hk
    obtain ⟨i,rfl,hi⟩ := back hk
    exact agree a i r rp hi
  · intro a b i k r rp ha hb
    obtain ⟨l,rfl,hl⟩ := back ha
    obtain ⟨m,rfl,hm⟩ := back hb
    exact (inj _ _ _ _ _ rp hl hm).trans f.injective.eq_iff.symm
  · intro a b w i k l r rp e ha hb hw
    obtain ⟨i',rfl,hi⟩ := back ha
    obtain ⟨k',rfl,hk⟩ := back hb
    obtain ⟨l',rfl,hl⟩ := back hw
    exact hits _ _ _ _ _ _ _ rp e hi hk hl

theorem mapped_rows (F : Map S P) (s : Schedule j L d q)
    (hp : (F (cone s.base)).atCond p)
    {color : I → Mu → Value P} (dec : ∀ i, F (cone (q i)) ≤ color i (d i).1)
    {edge : I → I → I → Value P} (low : ∀ i k l, L i k l → ∀ r, (edge i k l).atCond r) :
    CopyAt (Presentation.K (rep j)) edge color p := by
  refine ⟨s.value.1,fun a i => F (row s a i),?_,?_,?_,?_⟩
  · intro a
    rw [← map_iSup]
    exact OrderHomClass.mono F (le_cone.mpr (row_total s le_rfl a)) p hp
  · intro b i r _ h
    obtain ⟨t,ht⟩ := Map.reduction F r
    obtain ⟨_,_,n,rfl,_⟩ := ht _ h t le_rfl
    have le : row s b (s.Y (b,n)) ≤ cone (q (s.Y (b,n))) := by
      intro u hu w wu
      obtain ⟨v,vw,m,hm,g⟩ := hu w wu
      have e : m = n := congrArg Prod.snd (s.Y.injective hm)
      exact ⟨v,vw,by rw [← e]; exact g.1⟩
    rw [← s.same b n]
    exact (OrderHomClass.mono F le).trans (dec _) r h
  · intro a b i k r _ ha hb
    obtain ⟨t,ht⟩ := Map.reduction F r
    exact row_inj s (ht _ ha) (ht _ hb)
  · intro a b w i k l r _ e ha hb hw
    obtain ⟨t,ht⟩ := Map.reduction F r
    obtain ⟨_,_,n,rfl,_⟩ := ht _ ha t le_rfl
    obtain ⟨_,_,m,rfl,_⟩ := ht _ hb t le_rfl
    obtain ⟨_,_,o,rfl,_⟩ := ht _ hw t le_rfl
    exact low _ _ _ (s.cross _ _ _ e n m o) r

end Continuum.BooleanTest
end
