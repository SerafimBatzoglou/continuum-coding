module

public import Continuum.Verification
public import Continuum.Uniform

/-! # Single-tag Knaster forcing and the dense requirements in Section 12 -/

@[expose] public section
noncomputable section
namespace Continuum.Limits
open Cardinal Set

/-- Martin's axiom at the second uncountable cardinal, with stronger
conditions smaller. The dense sets need not be open. -/
def MA₂ : Prop :=
  ∀ (P : Type) [PartialOrder P] [Nonempty P], CCC P →
    ∀ (I : Type), #I ≤ ℵ_ 2 → ∀ D : I → Set P, (∀ i p, ∃ q ≤ p, q ∈ D i) →
      ∃ g : Set P, g.Nonempty ∧ DirectedOn (· ≥ ·) g ∧
        (∀ p ∈ g, ∀ q, p ≤ q → q ∈ g) ∧ ∀ i, ∃ p ∈ g, p ∈ D i

def Knaster (P : Type) [PartialOrder P] : Prop :=
  ∀ (I : Type) (f : I → P), ℵ₀ < #I →
    ∃ t : Set I, ℵ₀ < #t ∧ ∀ i ∈ t, ∀ j ∈ t, Compatible (f i) (f j)

theorem Knaster.ccc {P : Type} [PartialOrder P] (h : Knaster P) : CCC P := by
  intro t ht
  rw [← countable_coe_iff, ← mk_le_aleph0_iff]
  by_contra! big
  obtain ⟨u,hb,ok⟩ := h t Subtype.val big
  have inf : u.Infinite := fun fin => (lt_aleph0_iff_set_finite.mpr fin).not_ge hb.le
  obtain ⟨i,hi⟩ := inf.nonempty
  obtain ⟨j,hj,ne⟩ := (inf.sdiff (finite_singleton i)).nonempty
  exact ht j.property i.property (fun eq => ne (Subtype.ext eq)) (ok j hj i hi)

abbrev Task := Kappa × Kappa × Kappa × ℕ × ℕ

theorem task_bound : #Task ≤ ℵ_ 2 := by
  have k : #Kappa ≤ ℵ_ 2 := (mk_ord_toType _).le
  exact Size.prod k (Size.prod k (Size.prod k (mk_le_aleph0.trans (aleph0_le_aleph _))))

variable (L : Set Kappa → RealCode)

def demand (t : Task) : Set (Q L) :=
  let (x,y,z,m,k) := t
  let s := ({x,y,z} : Set Kappa)
  {q | s ⊆ q.supp ∧ k ≤ q.len ∧ (s.ncard = 3 → q ∈ Q.requirement L s m k)}

theorem dense (t : Task) (p : Q L) : ∃ q ≤ p, q ∈ demand L t := by
  obtain ⟨x,y,z,m,k⟩ := t
  let s : Set Kappa := {x,y,z}
  obtain ⟨q,le,sub,len⟩ := p.pad s (by simp [s]) k
  by_cases ok : s.ncard = 3
  · obtain ⟨r,hr,g⟩ := q.dense_requirement ok m k
    have e : Q.Ext r q := hr
    exact ⟨r,hr.trans le,sub.trans e.sub,len.trans e.longer,fun _ => g⟩
  · exact ⟨q,le,sub,len,fun h => (ok h).elim⟩

theorem reads {g : Set (Q L)} (dir : DirectedOn (· ≥ ·) g)
    (hits : ∀ t, ∃ p ∈ g, p ∈ demand L t) : Q.Reads g := by
  refine ⟨dir,?_⟩
  intro s hs m k
  obtain ⟨x,y,z,_,_,_,rfl⟩ := Set.ncard_eq_three.mp hs
  obtain ⟨p,hp,_,_,done⟩ := hits (x,y,z,m,k)
  exact ⟨p,hp,done hs⟩

theorem forcing_size : #(Q L) ≤ ℵ_ 2 := by
  let _ : Infinite Kappa := aleph0_le_mk_iff.mp
    ((aleph0_le_aleph 2).trans_eq (mk_ord_toType _).symm)
  exact Q.size.trans_eq (mk_ord_toType _)

theorem knaster : Knaster (Q L) := fun _ f h => Q.knaster f h

theorem meets (ma : MA₂) : ∃ g : Set (Q L), Q.Reads g := by
  obtain ⟨g,_,dir,_,hit⟩ := ma (Q L) (knaster L).ccc Task task_bound (demand L) (dense L)
  exact ⟨g,reads L dir hit⟩

end Continuum.Limits
end
