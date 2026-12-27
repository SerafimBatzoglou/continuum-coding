import OmegaAD.Book

/-! The quantifier over all tuple tests is used in the downward
direction only. A club copy goes up, including the order reflection. -/
noncomputable section
namespace OmegaAD.Tree
open Continuum Value Forcing BooleanTest StationaryName
variable {P Q : Type} [Preorder P] [Preorder Q] (π : Projection Q P)
    {R : Rel P} {p : Q}

theorem pl_inf (x y : Value P) : pull π (x ⊓ y) = pull π x ⊓ pull π y :=
  Value.ext fun _ => Iff.rfl

theorem pl_const (A : Prop) : pull π (const P A) = const Q A := Value.ext fun _ => Iff.rfl

theorem pl_all {X : Sort*} (f : X → Value P) : pull π (⨅ i, f i) = ⨅ i, pull π (f i) := by
  apply Value.ext
  intro r
  change (⨅ i, f i).atCond (π.proj r) ↔ _
  rw [all_at,all_at]
  rfl

theorem pl_neg (x : Value P) : pull π xᶜ = (pull π x)ᶜ := by
  apply Value.ext
  intro r
  constructor
  · exact fun h q k => h _ (π.mono k)
  · intro h q k v
    obtain ⟨w,l,m⟩ := π.lift r q k
    exact h w l (x.down m v)

theorem pl_sup (x y : Value P) : pull π (x ⊔ y) = pull π x ⊔ pull π y := by
  rw [← compl_compl (x ⊔ y),compl_sup,pl_neg,pl_inf,pl_neg,pl_neg,compl_inf,
    compl_compl,compl_compl]

theorem pl_normal (R : Rel P) : pull π (Rel.normal R) = Rel.normal (liftRel π R) := by
  simp only [Rel.normal,Rel.typed,Rel.trans,Rel.linear,Rel.project,Rel.extend,Rel.split,
    Rel.hausdorff,liftRel,pl_inf,pl_all,pl_neg,pl_sup,pl_const,pull_join]

theorem pl_test (R : Rel P) (Y : Forcing.Name P) :
    pull π (susTest (single R) Y) = susTest (single (liftRel π R)) (fun i => pull π (Y i)) := by
  simp only [susTest,pair,high,member,single,liftRel,pl_inf,pl_all,pl_neg,pl_sup,pl_const,
    pull_join,ite_true,Bool.false_eq_true,ite_false]

theorem descend_sus (h : (Sus (single (liftRel π R))).atCond p) :
    (Sus (single R)).atCond (π.proj p) := by
  apply (all_at ..).mpr
  intro Y
  change (pull π (susTest (single R) Y)).atCond p
  rw [pl_test]
  exact (all_at ..).mp h _

theorem pl_club (c : Forcing.Name P) :
    pull π (ClubValue c) = ClubValue (fun i => pull π (c i)) := by
  simp only [ClubValue,pl_inf,pl_all,pl_neg,pl_sup,pull_join]

def Copy.lift {T : I → Ground} {D : Roots T} (g : Copy D R (π.proj p)) :
    Copy D (liftRel π R) p where
  club i := pull π (g.club i)
  closed := by
    rw [← club_at,← pl_club]
    exact club_at.mpr g.closed
  graph a x i := pull π (g.graph a x i)
  total := by
    intro q a x k h v
    obtain ⟨r,l,i,b⟩ := g.total (π.mono k) h v
    obtain ⟨w,m,n⟩ := π.lift q r l
    exact ⟨w,m,i,(g.graph a x i).down n b⟩
  legal k := g.legal (π.mono k)
  order k := g.order (π.mono k)

theorem lift_receives {T : I → Ground} {e : Table} {r : P}
    (g : receives e T R r) (l : r ≤ π.proj p) :
    ∃ q ≤ p, receives e T (liftRel π R) q := by
  obtain ⟨D,m,⟨c⟩⟩ := g
  obtain ⟨q,k,n⟩ := π.lift p r l
  exact ⟨q,k,D,m,⟨Copy.lift π (c.down n)⟩⟩

end OmegaAD.Tree
