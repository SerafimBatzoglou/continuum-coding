import OmegaAD.Current
import Neutral.Mixture

/-! Count labels by deciding antichains, even for an alphabet of
size two to the aleph one. Every mixed name is represented. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Cardinal Value Iteration.ListName Set Neutral.Long
variable {P X : Type} [Preorder P]
abbrev J := FS.J
abbrev alphabet : Book Forcing.Lambda := fun _ => J
abbrev Prior := Past alphabet
abbrev Pair := Next alphabet
abbrev Final := Whole alphabet
abbrev Program := Run alphabet

theorem name_count (cc : ChainCondition (Order.succ ℵ₁) P)
    (s : #P ≤ Forcing.Lambda) (t : #X ≤ Forcing.Lambda) :
    #(Mix.Name P X) ≤ Forcing.Lambda := by
  choose D sub anti pred using fun n : Mix.Name P X =>
    antichain {p | ∃ x, (n.val x).atCond p}
  choose f hf using fun n (p : D n) => sub n p.property
  let pack (n : Mix.Name P X) : Spec.Sub (P × X) :=
    ⟨range (fun p : D n => (p.val,f n p)),
      mk_range_le.trans (Order.lt_succ_iff.mp (cc.thin (anti n)))⟩
  have l (n m : Mix.Name P X) (e : pack n = pack m) (x : X) : n.val x ≤ m.val x := by
    intro p h
    apply Value.regular
    intro q k
    obtain ⟨r,g,z,u,v⟩ := pred n q ⟨x,Value.down _ k h⟩
    have a := n.single z x (f n ⟨r,g⟩) (Value.down _ (u.trans k) h)
      (Value.down _ v (hf n ⟨r,g⟩))
    have b : (r,x) ∈ (pack n).val := ⟨⟨r,g⟩,Prod.ext rfl a.symm⟩
    rw [e] at b
    obtain ⟨w,c⟩ := b
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj c
    exact ⟨z,u,Value.down _ v (hf m w)⟩
  have inj : Function.Injective pack := by
    intro n m e
    have h : n.val = m.val := funext fun x => le_antisymm (l n m e x) (l m n e.symm x)
    cases n
    cases m
    congr
  exact (mk_le_of_injective inj).trans (Spec.count (prod FS.inf s t))

theorem encode (cc : ChainCondition (Order.succ ℵ₁) P)
    (s : #P ≤ Forcing.Lambda) (t : #X ≤ Forcing.Lambda) (A : Mix.System P X) :
    Nonempty (Mix.Coding A J) := by
  obtain ⟨f⟩ : Nonempty (Mix.Name P X ↪ J) :=
    (le_def ..).mp ((name_count cc s t).trans_eq (mk_ord_toType _).symm)
  let _ : Nonempty (Mix.Name P X) := ⟨Mix.Name.pure A.top⟩
  exact ⟨⟨fun e => e.elim (Mix.Name.pure A.top) (Function.invFun f),rfl,
    fun n => ⟨some (f n),Function.leftInverse_invFun f.injective n⟩⟩⟩

def graph {A : Set J} (p : Plan alphabet A) : Spec.Sub (J × J) := by
  let F (i : used p.val) := (i.val,(p.val i.val).get (Option.isSome_iff_ne_none.mpr i.property))
  exact ⟨range F,mk_range_le.trans ((mk_le_aleph0_iff.mpr p.small.to_subtype).trans
    aleph0_lt_aleph_one.le)⟩

theorem mem_graph {A : Set J} (p : Plan alphabet A) (x y : J) :
    (x,y) ∈ (graph p).val ↔ p.val x = some y := by
  constructor
  · rintro ⟨i,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (Option.some_get _).symm
  · intro e
    refine ⟨⟨x,show p.val x ≠ none by simp [e]⟩,Prod.ext rfl ?_⟩
    exact Option.some.inj ((Option.some_get (Option.isSome_iff_ne_none.mpr
      (show p.val x ≠ none by simp [e]))).trans e)

theorem plan_size (A : Set J) : #(Plan alphabet A) ≤ Forcing.Lambda := by
  have inj : Function.Injective (graph (A := A)) := by
    intro p q e
    apply Plan.ext
    funext i
    have d (j : J) := (mem_graph p i j).symm.trans ((show (i,j) ∈ (graph p).val ↔
      (i,j) ∈ (graph q).val by rw [e]).trans (mem_graph q i j))
    cases h : p.val i <;> cases k : q.val i <;> simp_all only [Option.some.injEq,
      reduceCtorEq,iff_false, false_iff]
    · exact (d _ rfl).elim
    · exact (d _ rfl).elim
  exact (mk_le_of_injective inj).trans (Spec.count
    (prod FS.inf (mk_ord_toType _).le (mk_ord_toType _).le))

end OmegaAD.CS
