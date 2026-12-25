module

public import Continuum.ProductCriterion
public import Continuum.TreeRealization
public import Continuum.IterationBranches

/-! # Choosing branches after the power set of θ may have changed -/

@[expose] public section
noncomputable section
namespace Continuum.LevelTree
open Cardinal Set

variable {θ ρ : Cardinal.{0}} {I : Type} {T : I → LevelTree ρ} {B : Set I}

/-- The family properties used at a selection step. -/
structure FamilyAt (θ : Cardinal.{0}) (T : I → LevelTree ρ) : Prop where
  normal : ∀ i, (T i).Normal
  split : ∀ i, (T i).Splitting
  width : ∀ i h, #((T i).level h) ≤ θ
  closed : ∀ i, NodeClosed θ (T i)
  independent : Independent θ T

theorem realized {A : Sealing.Arithmetic θ ρ} (F : I → Sealing.Realization A)
    (cc : ∀ u : Set I, #u < θ → ChainCondition ρ (∀ i : u, ↥(F i.val).nodes)) :
    FamilyAt θ (fun i => (F i).tree) :=
  ⟨fun i => (F i).normal,fun i => (F i).splitting,fun i => (F i).width,
   fun i => (F i).closed,Sealing.Realization.independent F cc⟩

namespace Product

def through (i : I) (h x : Index ρ) (q : Product θ T B) :=
  i ∈ q.supp ∧ ∃ m : x ∈ (T i).level h, q.val i ≤ ⟨x,h,m⟩

def named (inf : ℵ₀ ≤ θ) (norm : ∀ i, (T i).Normal) (p : Product θ T B)
    {i : I} (hi : i ∈ B) : BranchDecisions (T i) p where
  D := through i
  dense h q _ := by
    obtain ⟨r,l,m,k⟩ := dense inf q hi (norm i) h
    obtain ⟨⟨x,j,hx⟩,eq,a⟩ := (r.val i).project k
    change j = h at eq
    subst j
    exact ⟨r,l,x,m,hx,a⟩
  level d := d.2.choose
  unique := by
    rintro _ _ _ _ _ ⟨a,hx,l⟩ ⟨b,hy,k⟩ ⟨r,u,v⟩
    exact congrArg Node.val (Node.same ⟨r.val i,(u.2 i a).trans l,(v.2 i b).trans k⟩ rfl)
  coherent := by
    rintro _ _ _ _ _ _ lt ⟨a,hx,l⟩ ⟨b,hy,k⟩ ⟨r,u,v⟩
    exact Node.pred_of_lt ⟨r.val i,(u.2 i a).trans l,(v.2 i b).trans k⟩ lt

theorem branch_iff (reg : θ.IsRegular) (pow : ∀ κ < θ, θ ^ κ ≤ θ)
    (eq : Order.succ θ = ρ) (F : FamilyAt θ T) (p : Product θ T B) (i : I) :
    Nonempty (BranchDecisions (T i) p) ↔ i ∈ B := by
  refine ⟨?_,fun m => ⟨named reg.aleph0_le F.normal p m⟩⟩
  rintro ⟨d⟩
  by_contra away
  obtain ⟨f,y,_,bad⟩ := d.alternatives (F.split i) (le_refl p)
  obtain ⟨a,b,ne,z,u,v⟩ := single_cc reg (Sealing.roots_of_pow reg.aleph0_le pow I)
    eq F.independent away (fun j => (f j,y j))
  exact bad a b ne ⟨z.1,u.1,v.1⟩ ⟨z.2,u.2,v.2⟩

theorem selection (reg : θ.IsRegular) (pow : ∀ κ < θ, θ ^ κ ≤ θ)
    (eq : Order.succ θ = ρ) (F : FamilyAt θ T) (B : Set I) :
    ShortClosed θ (Product θ T B) ∧ ChainCondition ρ (Product θ T B) ∧
    (∀ u : Set I, #u < θ → Disjoint u B → PreservesCC ρ (Product θ T B) (Slice T u)) ∧
    (∀ i ∉ B, PreservesCC ρ (Product θ T B) (T i).Node) ∧
    ∀ (p : Product θ T B) i, Nonempty (BranchDecisions (T i) p) ↔ i ∈ B := by
  have high : RegularHeight ρ := by
    rw [← eq]
    exact ⟨isRegular_succ reg.aleph0_le,reg.aleph0_le.trans_lt (Order.lt_succ _)⟩
  have few := Sealing.roots_of_pow reg.aleph0_le pow I
  exact ⟨shortClosed reg (fun i _ => F.closed i) high.unct.le,cc reg few eq F.independent,
    fun _ small away => PreservesCC.product high (product_cc reg few eq F.independent small away),
    fun _ away => PreservesCC.product high (single_cc reg few eq F.independent away),
    branch_iff reg pow eq F⟩

end Product

/-- Above the first infinite level splitting supplies countably many distinct nodes. -/
theorem width_lower {L : LevelTree ρ} (norm : L.Normal) (sp : L.Splitting) (i : Index ρ) :
    #(Iio i) ≤ #(L.level i) := by
  obtain ⟨v,m⟩ := L.onto i
  let x : L.Node := ⟨v,i,m⟩
  have alt (a : Iio i) : ∃ y : L.Node, y.height = i ∧
      ∃ w : L.Node, y ≤ w ∧ Incompatible x w ∧ (∀ k, a.val < k → w.height ≤ k) ∧
        ∃ t : L.Node, t.height = a.val ∧ x ≤ t ∧ y ≤ t := by
    obtain ⟨t,h,l⟩ := x.project (show a.val ≤ i from a.property.le)
    obtain ⟨b,c,bt,ct,ne,_,e,n⟩ := sp t
    have one : ∃ w : L.Node, w ≤ t ∧ w.height = b.height ∧ Incompatible x w := by
      by_cases g : Compatible x b
      · obtain ⟨z,zx,zb⟩ := g
        have bx : x ≤ b := by
          rcases Node.comparable (show Compatible x b from ⟨z,zx,zb⟩) with u|u
          · exact u
          · exact (Node.same ⟨b,u,le_rfl⟩ (le_antisymm (Node.height_le u)
              (n i (h.trans_lt a.property)))).le
        refine ⟨c,ct,e.symm,?_⟩
        rintro ⟨z,u,d⟩
        exact ne (Node.same ⟨z,u.trans bx,d⟩ e)
      · exact ⟨b,bt,rfl,g⟩
    obtain ⟨w,wt,we,bad⟩ := one
    have least (k) (lt : a.val < k) := we.le.trans (n k (h.trans_lt lt))
    have ex : ∃ y ≤ w, y.height = i := by
      rcases (least i a.property).eq_or_lt with e'|l'
      · exact ⟨w,le_rfl,e'⟩
      · exact norm w i l'
    obtain ⟨y,yw,ey⟩ := ex
    exact ⟨y,ey,w,yw,bad,least,t,h,l,yw.trans wt⟩
  choose y hy w yw bad least t ht xt yt using alt
  let f : Iio i → L.level i := fun a => ⟨(y a).val,hy a ▸ (y a).mem⟩
  have diff (a b : Iio i) (l : a < b) (e : f a = f b) : False := by
    have eq : y a = y b := Node.ext (congrArg Subtype.val e)
    have co : Compatible (t b) (w a) := ⟨y a,eq.le.trans (yt b),yw a⟩
    have h := (least a b.val l).trans_eq (ht b).symm
    have le : t b ≤ w a := by
      rcases Node.comparable co with u|u
      · exact u
      · exact (Node.same co (le_antisymm (Node.height_le u) h)).le
    exact bad a ⟨x,le_rfl,(xt b).trans le⟩
  apply mk_le_of_injective (f := f)
  intro a b eq
  rcases lt_trichotomy a b with h|h|h
  · exact (diff _ _ h eq).elim
  · exact h
  · exact (diff _ _ h eq.symm).elim

def FamilyAt.numbered {L : I → LevelTree ℵ₁} (F : FamilyAt ℵ₀ L) (j : I) :
    Iteration.Numbered (L j) :=
  Iteration.Numbered.of_count (F.normal j) fun i le => le_antisymm (F.width j _) (by
    have low := width_lower (F.normal j) (F.split j) i
    have b := mk_le_mk_of_subset (Iio_subset_Iio le)
    rw [← Index.rank_card,Iteration.firstLevel,Index.rank_ofOrd,Ordinal.card_omega0] at b
    exact b.trans low)

end Continuum.LevelTree
end
