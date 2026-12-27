import OmegaAD.DecodedOrder

/-! Ordinary verification of the step tests in an arbitrary current
universe. The activation value need not be computed in that universe.
The uniform result only needs the three facts forced on its support. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Value Set OmegaAD.Tree OmegaAD.Selection Neutral.Long
variable {P : Type} [Preorder P] {e : Table} {T : I → Ground}
  {R : Rel P} {A : Value P}

def guard (A : Value P) (R : Rel P) : Rel P := fun a x b y => A ⊓ R a x b y

structure Applicable (e : Table) (T : I → Ground) (A : Value P) (R : Rel P) : Prop where
  typed : A ≤ Rel.normal R
  single : Sparse (guard A R)
  products : ∀ D : Roots T, source e D.support →
    Sparse (liftRel (first P D.Cond) (guard A R))

theorem applicable (as61 : AS61) (s : Sound P) (pr : Protected e T P) (R : Rel P) :
    Applicable e T (active e T R) R :=
  ⟨fun _ h => h.1,work_sparse ..,work_product as61 s.points pr R⟩

theorem pruned {a : Value Unit} {U : Ground} (on : a.atCond ())
    (h : Applicable e T a (U.name Unit)) (base : FS.GroundCC e T) : Spec.Verified e T U := by
  have eq : guard a (U.name Unit) = U.name Unit := by
    funext i x j y
    apply Value.ext
    rintro ⟨⟩
    exact and_iff_right on
  have v := h.single
  rw [eq] at v
  apply Spec.local_step v base
  intro D m
  have t := h.products D m
  rw [eq] at t
  refine ⟨fun k => U.typed k,fun k g w => U.linear g w k,?_⟩
  intro z G d leg high line
  let F (i : I) (x : ℕ) (p : Unit × D.Cond) := G i x p.2
  apply t.noChain ((),z) F (fun _ _ _ _ l => d l.2) (fun _ _ _ => leg _ _ _)
  · intro q l i
    obtain ⟨r,k,b,j,x,n⟩ := high _ l.2 i
    exact ⟨((),r),⟨le_rfl,k⟩,b,j,x,n⟩
  exact fun _ k _ _ l _ _ v w => line _ k.2 _ _ l _ _ v w

def Uniform : Prop :=
  ∀ {e : Table} {T : I → Ground}, FS.GroundCC e T →
  ∀ {a : Value Unit} {r : Rel Unit}, Applicable e T a r →
  ∀ {X Y : Type} (d : Reading X Y), d.Full →
    (¬a.atCond () ∧ ∀ x y, d.le a r x y) ∨
    (a.atCond () ∧ ∃ U : Ground, U.name Unit = r ∧ Spec.Verified e T U ∧
      Presents U (Option X) (d.le a r) none (fun x => interprets U (x.map d.sheet)))

theorem uniform : Uniform := by
  intro e T base a r h X Y d full
  by_cases m : a.atCond ()
  · obtain ⟨U,rfl⟩ := Spec.read_tree (h.typed _ m)
    exact Or.inr ⟨m,U,rfl,pruned m h base,d.quotient full m U⟩
  exact Or.inl ⟨m,d.trivial_order m r⟩

end OmegaAD.CS
