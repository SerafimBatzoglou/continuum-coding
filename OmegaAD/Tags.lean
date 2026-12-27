import OmegaAD.Cut

noncomputable section
namespace OmegaAD.Spec
open Continuum Moore.Iteration.Skolem Set OmegaAD.Tree
variable {T : Ground} {R : Type} [Preorder R]

abbrev TaskSet (T : Ground) := {D : Set (Cond T) // DenseIn D}
inductive Tag (T : Ground) where
| ord (a : I)
| pt (p : Cond T)
| ds (u : TaskSet T)

namespace Tag

def first {U : Request T R} {K : Side R} (G : U.Guide K) (p : Cond T) : Outputs (Tag T) :=
  ⟨range (fun v => ord (G.cutoff p v)),countable_range _⟩

def later {U : Request T R} {K : Side R} (G : U.Guide K) (p : Cond T) (a : I) :
    Outputs (Tag T) :=
  ⟨⋃ w, insert (ord (G.bound p a w)) (pt '' (G.pool p a w).val),
    countable_iUnion fun w => ((G.pool p a w).property.image _).insert _⟩

def guide (u : Aux T Unit) (D : TaskSet T) : (task D.property).Guide ordinary :=
  Classical.choice ((task D.property).guide ordinary u)

def noneOut (T : Ground) : Outputs (Tag T) := ⟨∅,countable_empty⟩

def base (u : Aux T Unit) : Rule (Tag T)
  | [ord a] => ⟨{ds ⟨_,dense_tall T a⟩},countable_singleton _⟩
  | [pt p] => ⟨{ord p.ht,ds ⟨_,dense_cmp p⟩},(countable_singleton _).insert _⟩
  | [pt p,ord a] =>
    ⟨range (fun f : Finset (ℕ × ℚ) => pt (gain p a f)),countable_range _⟩
  | [pt p,ds D] => first (guide u D) p
  | [pt p,ord a,ds D] => later (guide u D) p a
  | _ => noneOut T

def extra {U : Request T R} {K : Side R} (G : U.Guide K) : Rule (Tag T)
  | [pt p] => first G p
  | [pt p,ord a] => later G p a
  | _ => noneOut T

structure Trace (u : Aux T Unit) (S : Set (Tag T)) where
  cut : I
  limit : cut ∈ limits
  initial : ∀ a, ord a ∈ S ↔ a < cut
  small : S.Countable
  closed : Closed (base u) S

namespace Trace
variable {S : Set (Tag T)} {u : Aux T Unit} (H : Trace u S)

def core : Core T where
  cut := H.cut
  limit := H.limit
  pts := pt ⁻¹' S
  small := H.small.preimage (fun _ _ => pt.inj)
  low p m := (H.initial _).mp (H.closed [pt p] (by simpa using m) (Or.inl rfl))
  closed := by
    intro p m a k s f l h
    have j := (H.initial a).mpr k
    refine ⟨gain p a s,?_,?_⟩
    · apply H.closed [pt p,ord a] (by simp [show pt p ∈ S from m,j])
      exact ⟨f.toFinset,by simp⟩
    · have b : p.ht ≤ a ∧ s.Finite ∧ Room (p.value a) s := ⟨l,f,h⟩
      rw [gain,dite_eq_left b]
      obtain ⟨e,z,_,w⟩ := (reaches T a p l a le_rfl s f h).choose_spec
      exact ⟨e,z,w⟩

theorem reads {U : Request T R} {K : Side R} (G : U.Guide K)
    (one : ∀ p, pt p ∈ S → (first G p).val ⊆ S)
    (two : ∀ p, pt p ∈ S → ∀ a, ord a ∈ S → (later G p a).val ⊆ S) :
    H.core.Reads U K := by
  refine ⟨G,fun p m => ⟨fun v => (H.initial _).mp (one p m (mem_range_self v)),?_⟩⟩
  intro a l w
  have sub := two p m a ((H.initial a).mpr l)
  exact ⟨(H.initial _).mp (sub (mem_iUnion.mpr ⟨w,Or.inl rfl⟩)),
    fun _ e => sub (mem_iUnion.mpr ⟨w,Or.inr (mem_image_of_mem _ e)⟩)⟩

def model : Model T where
  toCore := H.core
  sets := Subtype.val '' (ds ⁻¹' S)
  few := (H.small.preimage (fun _ _ => ds.inj)).image _
  reflect := by
    rintro _ ⟨D,m,rfl⟩
    have j : ds D ∈ S := m
    exact ⟨D.property,H.reads (guide u D)
      (fun p hp => H.closed [pt p,ds D] (by simp [hp,j]))
      (fun p hp a ha => H.closed [pt p,ord a,ds D] (by simp [hp,ha,j]))⟩
  height a l := ⟨⟨_,dense_tall T a⟩,
    H.closed [ord a] (by simp [(H.initial a).mpr l]) rfl,rfl⟩
  decide p m := ⟨⟨_,dense_cmp p⟩,H.closed [pt p] (by simp [show pt p ∈ S from m]) (Or.inr rfl),rfl⟩

theorem additional {U : Request T R} {K : Side R} {G : U.Guide K}
    (h : Closed (extra G) S) : H.model.Reads U K :=
  H.reads G (fun p m => h [pt p] (by simp [m]))
    (fun p m a l => h [pt p,ord a] (by simp [m,l]))

end Trace

theorem many (u : Aux T Unit) (g : Rule (Tag T)) {B : Bits} (st : Stationary B) :
    ∃ S : Set (Tag T), ∃ H : Trace u S, H.cut ∈ B ∧ Closed g S := by
  obtain ⟨δ,t,l,M,s,c,d⟩ :=
    cuts (ord (T := T)) (fun _ _ => ord.inj) (together (base u) g) st
  exact ⟨M,⟨δ,l,d,s,(closed_union.mp c).1⟩,t,(closed_union.mp c).2⟩

end Tag
end OmegaAD.Spec
