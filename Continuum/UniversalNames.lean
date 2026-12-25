import Continuum.CopyReading

/-! # One countable hypergraph for all new presentations, in both directions -/

noncomputable section
namespace Continuum.BooleanTest.Universal
open Value Language Source Presentation Presented

variable {P X : Type} [Preorder P] {p q r : P} {t : ℕ → Value P}
    {D : Triples X} {f : ℕ → X → Value P} {u : Seq}

open Cardinal

/-- Use the existing composition of named copies with the inclusion
of the countable graph into κ. The color predicate confines the output
to the range of this inclusion. -/
theorem of_reading (F : PermutationAt p) (h : Reads F u t) :
    ∃ g, Embeds p t (K u) g := by
  obtain ⟨e⟩ : Nonempty (Vertex u ↪ Kappa) := (le_def _ _).mp
    ((mk_le_aleph0.trans (aleph0_le_aleph 2)).trans_eq (mk_ord_toType _).symm)
  obtain ⟨v⟩ : Nonempty Mu := mk_ne_zero_iff.mp
    ((mk_ord_toType _).symm ▸ (aleph0_lt_aleph_one.ne_zero))
  let color := fun i (_ : Mu) => Value.const P (i ∈ Set.range e)
  let low := fun i j k => Value.const P (∃ x y z, e x = i ∧ e y = j ∧ e z = k ∧ K u x y z)
  have initial : CopyAt (K u) low color p := by
    refine ⟨v,fun x i => Value.const P (e x = i),fun x => pick (e x) rfl,
      fun x _ _ _ a => ⟨x,a⟩,?_,fun x y z _ _ _ _ _ a b c d => ⟨x,y,z,b,c,d,a⟩⟩
    intro x y i j q _ a b
    change e x = i at a
    change e y = j at b
    rw [← a,← b,e.injective.eq_iff]
  obtain ⟨_,f,total,sub,inj,maps⟩ := NamedCopy.compose F le_rfl initial
  refine ⟨fun i x => f i (e x),?_,?_,?_⟩
  · intro i q l a
    apply (some_at ..).mpr
    intro s d
    obtain ⟨r,b,x,m⟩ := (some_at ..).mp (total i q l ((live_iff h l i).mpr a)) s d
    obtain ⟨y,rfl⟩ := (show x ∈ Set.range e from sub i x r (b.trans (d.trans l)) m)
    exact ⟨r,b,y,m⟩
  · intro i j x y q l a b
    exact (inj i j _ _ _ l a b).trans e.injective.eq_iff
  · intro i j k x y z q l a b c d
    obtain ⟨x',y',z',hx,hy,hz,u⟩ := maps i j k _ _ _ q l ((linked_iff h l i j k).mpr a) b c d
    rwa [e.injective hx,e.injective hy,e.injective hz] at u

theorem copy_iff (p : P) (t : ℕ → Value P) (u : Seq) :
    (∃ g, Embeds p t (K u) g) ↔ ∃ F : PermutationAt p, Reads F u t :=
  ⟨fun ⟨_,h⟩ => h.reads,fun ⟨F,h⟩ => of_reading F h⟩

/-- The right side says that the named real is the pullback of a
fixed ground presentation of ω+j along a named permutation of ℕ. -/
theorem universal (j : Mu) :
    Countable (Tags.Slot j) ∧ ∀ (P : Type) [Preorder P] (p : P) (t : ℕ → Value P),
      (∃ g, Embeds p t (K (Tags.rep j)) g) ↔
        ∃ F : PermutationAt p, Reads F (Tags.rep j) t :=
  ⟨countable_vertex _,fun _ _ _ _ => copy_iff ..⟩

end Continuum.BooleanTest.Universal
end
