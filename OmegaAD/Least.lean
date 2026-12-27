import OmegaAD.Branch

/-! Abraham and Shelah (Sh:403) Lemma 6.1, specialized to the tagged
finite disjoint union on s, with a normal Suslin target. This is a named
external input. Restriction, dimension minimization and transfer to
a downward pattern are proved here. -/
noncomputable section
namespace OmegaAD.Tree
open Continuum Value Forcing Pattern Cardinal StationaryName
variable {T : I → Ground} {e : Table} {P : Type} [Preorder P] {R : Rel P}
    {p : P} {D : Roots T}

def AS61 : Prop :=
  ∀ (P : Type) [Preorder P] [Nonempty P], ClosurePoints ℵ₁ P →
    ∀ (T : I → Ground) (s : S), s.Nonempty →
    (∀ E : Roots T, E.support ⊆ s → ∀ pol, E.Finds P pol) →
    ∀ (R : Rel P) (p : P), (Rel.normal R).atCond p → (Sus (single R)).atCond p →
    ∀ D : Roots T, D.support ⊆ s → Nonempty (D.AllBranch R p) →
    (∀ q ≤ p, ∀ E : Roots T, E.support ⊆ s → Fintype.card E.X < Fintype.card D.X →
       ¬ Nonempty (E.AllBranch R q)) → ∃ q ≤ p, Nonempty (Copy D R q)

def receives (e : Table) (T : I → Ground) (R : Rel P) (p : P) :=
  ∃ E : Roots T, source e E.support ∧ Nonempty (Copy E R p)

theorem least (as61 : AS61) (cp : ClosurePoints ℵ₁ P) (pr : Protected e T P)
    (ok : source e D.support) (norm : (Rel.normal R).atCond p)
    (sus : (Sus (single R)).atCond p) {z : D.Cond}
    (ch : Chain (liftRel (first P D.Cond) R) (p,z)) :
    ∃ q ≤ p, receives e T R q := by
  let _ : Nonempty P := ⟨p⟩
  have rule : Rule (source e) := rule_ground _ _ _
  let B : Set ℕ := {n | ∃ q ≤ p, ∃ E : Roots T, E.support ⊆ D.support ∧
    Fintype.card E.X = n ∧ Nonempty (E.AllBranch R q)}
  have b : B.Nonempty := ⟨Fintype.card D.X,p,le_rfl,Roots.reroot z,Finset.Subset.refl _,
    rfl,⟨Roots.localize ch⟩⟩
  obtain ⟨n,⟨q,k,E,sub,rfl,m⟩,min⟩ := wellFounded_lt.has_min B b
  obtain ⟨r,l,h⟩ := as61 P cp T D.support D.nonempty
    (fun F f => pr F (rule.down f F.nonempty ok)) R q (Value.down _ k norm)
    (Value.down _ k sus) E sub m (fun u i F f lt g => min _ ⟨u,i.trans k,F,f,rfl,g⟩ lt)
  exact ⟨r,l.trans k,E,rule.down sub E.nonempty ok,h⟩

end OmegaAD.Tree
