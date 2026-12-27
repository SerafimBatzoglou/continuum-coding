import SingularMain
/-! Coding an arbitrary small transitive set from a single subset of the
predecessor. The two inner-model tools used here are stated separately
at their general scope, with no preservation or constructibility premise
about small sets. -/
noncomputable section
namespace Singular.Inner
open Continuum Godel Cardinal Ordinal
variable {M : Z → Prop} {D R : Z}

def Square (M : Z → Prop) :=
  ∀ D : Z, M D → D.IsOrdinal → ℵ₀ ≤ D.card →
    ∃ F : Z, M F ∧ ∃ e : (↥D × ↥D) ↪ ↥D, ∀ (x y : ↥D) (z : Z),
      pr (pr x.val y.val) z ∈ F ↔ (e (x,y)).val = z

def rel (D R : Z) (x y : ↥D) := pr x.val y.val ∈ R

def Collapse (M : Z → Prop) :=
  ∀ D R : Z, M D → M R → R ⊆ op .prod D D → WellFounded (rel D R) →
    ∃ f : ↥D → Z, (∀ i, M (f i)) ∧
      ∀ i z, z ∈ f i ↔ ∃ j, rel D R j i ∧ f j = z

/-- Jech 13.9, followed internally by 3.5 and 6.11 (example 6.13).
This is the sole added outside input for the local agreement lemma. -/
def Jech :=
  ∀ A : Z, Criteria (ClassOf A) → Square (ClassOf A) ∧ Collapse (ClassOf A)

theorem encode (c : Criteria M) (sq : Square M) (h : ∀ z : Z, z ⊆ D → M z)
    (o : D.IsOrdinal) (inf : ℵ₀ ≤ D.card) (r : ↥D → ↥D → Prop) :
    ∃ R, M R ∧ R ⊆ op .prod D D ∧ rel D R = r := by
  have d := h D (fun _ a => a)
  obtain ⟨F,u,e,g⟩ := sq D d o inf
  let B := D.sep (fun z => ∃ x y, r x y ∧ (e (x,y)).val = z)
  have b := h B (fun _ m => (ZFSet.mem_sep.mp m).1)
  let E := op .prod (op .prod D D) B
  let S := op .cap F E
  let R := op .dom S S
  have s : M S := c.operations .cap u (c.operations .prod (c.operations .prod d d) b)
  have keys {x y : Z} (n : pr x y ∈ S) : x ∈ op .prod D D ∧ y ∈ B := by
    obtain ⟨_,k⟩ := (op_mem .cap).mp n
    obtain ⟨a,m,t,j,eq⟩ := (op_mem .prod).mp k
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact ⟨m,j⟩
  refine ⟨R,c.operations .dom s s,?_,?_⟩
  · intro x m
    obtain ⟨y,n⟩ := (op_mem .dom).mp m
    exact (keys n).1
  funext x y
  apply propext
  constructor
  · intro m
    obtain ⟨z,n⟩ := (op_mem .dom).mp m
    have t := (g x y z).mp ((op_mem .cap).mp n).1
    obtain ⟨_,x',y',l,k⟩ := ZFSet.mem_sep.mp (keys n).2
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (e.injective (Subtype.ext (t.trans k.symm)))
    exact l
  · intro m
    have j : (e (x,y)).val ∈ B := ZFSet.mem_sep.mpr ⟨(e _).property,x,y,m,rfl⟩
    have i : pr x.val y.val ∈ op .prod D D :=
      (op_mem .prod).mpr ⟨_,x.property,_,y.property,rfl⟩
    exact (op_mem .dom).mpr ⟨_,(op_mem .cap).mpr
      ⟨(g x y _).mpr rfl,(op_mem .prod).mpr ⟨_,i,_,j,rfl⟩⟩⟩

theorem recover (c : Criteria M) (sq : Square M) (col : Collapse M)
    (h : ∀ z : Z, z ⊆ D → M z) (o : D.IsOrdinal) (inf : ℵ₀ ≤ D.card)
    {x U : Z} (tr : U.IsTransitive) (m : x ∈ U) (sz : U.card ≤ D.card) :
    M x := by
  let _ : Nonempty (↥U) := ⟨⟨x,m⟩⟩
  obtain ⟨e⟩ : Nonempty (Height.Idx U ↪ Height.Idx D) := (Cardinal.le_def _ _).mp sz
  let i := ((Height.enum U).symm.toEmbedding.trans e).trans (Height.enum D).toEmbedding
  let f := Function.invFun i
  have onto : Function.Surjective f := Function.invFun_surjective i.injective
  let r := fun a b : ↥D => (f a).val ∈ (f b).val
  obtain ⟨R,g,b,eq⟩ := encode c sq h o inf r
  have wf : WellFounded r := InvImage.wf (fun j => (f j).val) ZFSet.mem_wf
  obtain ⟨k,u,a⟩ := col D R (h D (fun _ t => t)) g b (eq.symm ▸ wf)
  rw [eq] at a
  have match' (j : ↥D) : k j = (f j).val := by
    induction j using wf.induction with
    | h j ih =>
      apply ZFSet.ext
      intro z
      rw [a]
      constructor
      · rintro ⟨l,t,rfl⟩
        rw [ih l t]
        exact t
      · intro t
        obtain ⟨l,el⟩ := onto ⟨z,tr _ (f j).property t⟩
        have lt : r l j := by unfold r; rw [el]; exact t
        exact ⟨l,lt,(ih l lt).trans (congrArg Subtype.val el)⟩
  obtain ⟨j,ej⟩ := onto ⟨x,m⟩
  have eq' : k j = x := (match' j).trans (congrArg Subtype.val ej)
  exact eq' ▸ u j

theorem localH (j : Jech) {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ) (h : PowerL κ)
    {x : Z} (m : Height.At (Order.succ κ) x) : ClassOf ∅ x := by
  obtain ⟨U,tr,sz,n⟩ := m
  obtain ⟨s,c⟩ := j ∅ (criteria _)
  have eq : κ.ord.toZFSet.card = κ := (card_toZFSet _).trans (card_ord _)
  exact recover (criteria _) s c h (ZFSet.isOrdinal_toZFSet _) (inf.trans_eq eq.symm) tr n
    ((Order.lt_succ_iff.mp sz).trans_eq eq.symm)

theorem localIff (j : Jech) : PowerL K ↔ Recipe.GroundL := by
  refine ⟨fun h x m => localH j (aleph0_le_aleph _) h ?_,fun h => allPowerL h le_rfl⟩
  rw [← height]
  exact m

open SingularHeight SingularProduct
theorem original (j : Jech) :
    Consequences tau ∧ (PowerL K → Published → CanForce tau) :=
  ⟨conclusions,fun h => localGround.2 ((localIff j).mp h)⟩

end Singular.Inner
end
