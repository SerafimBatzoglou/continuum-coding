import OmegaAD.TraceOld

/-! A properness witness gives simultaneous closure points in
any prescribed stationary set. Partial functions need only uniqueness
at compatible conditions. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Cardinal StationaryName Value Moore.Iteration.Skolem Set
variable {P X U : Type} [Preorder P]

namespace Bound
variable [Countable U] (F : U → I → I → P → Prop)
def D (u : U) (a : I) :=
  {p | (∃ b r, p ≤ r ∧ F u a b r) ∨ (∀ b r, F u a b r → ¬Compatible p r)}

omit [Countable U] in
theorem dense (u : U) (a : I) (p : P) : ∃ q ≤ p, q ∈ D F u a := by
  by_cases h : ∀ b r, F u a b r → ¬Compatible p r
  · exact ⟨p,le_rfl,Or.inr h⟩
  push Not at h
  obtain ⟨b,r,m,q,e,l⟩ := h
  exact ⟨q,e,Or.inl ⟨b,r,l,m⟩⟩

variable (c : P → X) (d : Set P → X)
abbrev idx : I → I ⊕ X := Sum.inl
abbrev obj : X → I ⊕ X := Sum.inr

def rule (p : P) (a : I) : Rule (I ⊕ X)
  | [] => ⟨{obj (c p),idx a},(countable_singleton _).insert _⟩
  | [.inl i] => ⟨range (fun u => obj (d (D F u i))),countable_range _⟩
  | [.inr x,.inl i] => witnesses (fun u j => ∃ r s, c r = x ∧ r ≤ s ∧ F u i j s) idx
  | _ => ⟨∅,countable_empty⟩

def lift (f : Finset X → Set X) (sm : ∀ a, (f a).Countable) : Rule (I ⊕ X) := by
  classical
  exact fun l => ⟨obj '' f (l.filterMap Sum.getRight?).toFinset,(sm _).image _⟩

theorem sub {f : Finset X → Set X} {sm : ∀ a, (f a).Countable}
    {S} (h : Closed (lift f sm) S) (a : Finset X) (k : (a : Set X) ⊆ obj ⁻¹' S) :
    f a ⊆ obj ⁻¹' S := by
  classical
  have t : ∀ x ∈ a.toList.map obj, x ∈ S := by
    intro x y
    obtain ⟨r,m,rfl⟩ := List.mem_map.mp y
    exact k (Finset.mem_toList.mp m)
  intro x m
  apply h _ t
  unfold lift
  dsimp only
  exact mem_image_of_mem _ (by simpa [obj,List.filterMap_map,Function.comp_def] using m)

theorem hit (pr : Moore.PhiTree.Proper P)
    (one : ∀ u a b j r s, F u a b r → F u a j s → Compatible r s → b = j)
    (p : P) (b : I) {B : Bits} (st : Stationary B) :
    ∃ q ≤ p, ∃ a > b, a ∈ B ∧
      ∀ u i, i < a → ∀ j r, r ≤ q → F u i j r → j < a := by
  obtain ⟨X,c,d,f,inj,sm,h⟩ := pr
  obtain ⟨a,y,_,S,cnt,z,cut⟩ := Spec.cuts (idx (X := X)) Sum.inl_injective
    (together (rule F c d p b) (lift f sm)) st
  obtain ⟨w,v⟩ := closed_union.mp z
  have l := w [] (by simp)
  obtain ⟨q,k,g⟩ := h (obj ⁻¹' S) (cnt.preimage Sum.inr_injective) (sub v) p (l (Or.inl rfl))
  refine ⟨q,k,a,(cut _).mp (l (Or.inr rfl)),y,?_⟩
  intro u i e j r m t
  have n := (cut _).mpr e
  have d' : obj (d (D F u i)) ∈ S :=
    w [.inl i] (by simp [show Sum.inl i ∈ S from n]) (mem_range_self u)
  obtain ⟨s,f',inside,co⟩ := g _ d' (dense F u i) r m
  obtain ⟨j',s',ss,c'⟩ := f'.resolve_right
    (fun no => no j r t (by obtain ⟨x,h₁,h₂⟩ := co; exact ⟨x,h₂,h₁⟩))
  have x : Sum.inr (c s) ∈ S := inside
  obtain ⟨j'',i',s₁,s₂,e₁,l',t'⟩ :=
    witness (φ := fun u j => ∃ r a, c r = c s ∧ r ≤ a ∧ F u i j a) (tag := idx)
      (w [.inr (c s),.inl i] (by simp [x,show Sum.inl i ∈ S from n])) (j := u)
      ⟨j',s,s',rfl,ss,c'⟩
  obtain rfl := inj e₁
  obtain ⟨o,h₁,h₂⟩ := co
  exact (one _ _ _ _ _ _ t t' ⟨o,h₁,h₂.trans l'⟩).trans_lt ((cut _).mp i')

end Bound
end OmegaAD.CS
