import OmegaAD.MixCount

/-! Schedule all relation names on the fixed set of countable
plans. This book and all support bounds precede the choice of orders. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Cardinal Value Iteration.ListName Set Neutral.Long
open OmegaAD.Selection OmegaAD.Tree
open Moore.Iteration (readSet positive)

abbrev Page := FS.Address → Spec.Sub Final
def Cofinal (B : J → Page) := ∀ w : Page, ∀ a : J, ∃ b ≥ a, B b = w

theorem schedule : ∃ B, Cofinal B := by
  classical
  have sm : #Page ≤ Forcing.Lambda :=
    Spec.functions FS.addr_size (Spec.count (plan_size univ))
  obtain ⟨e⟩ : Nonempty ((Page × J) ↪ J) :=
    (le_def _ _).mp ((prod FS.inf sm (mk_ord_toType _).le).trans_eq (mk_ord_toType _).symm)
  let blank : Page := fun _ => ⟨∅,by rw [mk_eq_zero _]; exact zero_le⟩
  refine ⟨Function.extend e Prod.fst (fun _ => blank),?_⟩
  intro w a
  have ex : ∃ b, a ≤ e (w,b) := by
    by_contra! lt
    let f : J → Iio a := fun b => ⟨e (w,b),lt b⟩
    have inj : Function.Injective f := fun _ _ eq =>
      congrArg Prod.snd (e.injective (congrArg Subtype.val eq))
    exact (Index.small a).not_ge ((mk_ord_toType _).ge.trans (mk_le_of_injective inj))
  obtain ⟨b,hb⟩ := ex
  exact ⟨_,hb,e.injective.extend_apply _ _ _⟩

theorem bounded (w : Page) : ∃ i : J, ∀ a, ∀ p ∈ (w a).val, used p.val ⊆ Iio i := by
  have one (p : Final) : ∃ b : J, used p.val ⊆ Iio b := by
    obtain ⟨b,k⟩ := FS.small_bound ((mk_le_aleph0_iff.mpr p.small.to_subtype).trans
      aleph0_lt_aleph_one.le) (fun x : used p.val => x.val)
    exact ⟨b,fun x m => k ⟨x,m⟩⟩
  choose b hb using one
  choose c hc using fun a => FS.small_bound (w a).property (fun p : (w a).val => b p.val)
  obtain ⟨d,hd⟩ := FS.small_bound FS.addr_size c
  exact ⟨d,fun a p m _ v => lt_trans (show _ < b p from hb p v)
    ((hc a ⟨p,m⟩).trans (hd a))⟩

def request (w : Page) (i : J) [Preorder (Prior i)] : Rel (Prior i) :=
  fun a x b y => readSet ((fun p : Final => p.cut i) '' (w ((a,x),(b,y))).val)

variable {W : Program} (v : W.Valid) {B : J → Page}

theorem scheduled (co : Cofinal B)
    (cc : @ChainCondition (Order.succ ℵ₁) Final W.last) :
    let _ := W.last
    ∀ R : Rel Final, ∃ i : J, let _ := W.before i
      R = liftRel (W.initCut v i).map (request (B i) i) := by
  intro inst R
  let _ := inst
  choose s hs hw using fun z : FS.Address => positive (edge R z.1 z.2)
  let w : Page := fun z => ⟨s z,Order.lt_succ_iff.mp (cc.thin (hs z))⟩
  obtain ⟨j,k⟩ := bounded w
  obtain ⟨i,l,m⟩ := co w j
  let _ := W.before i
  let π := W.initCut v i
  have sub (z) : s z ⊆ range π.send := by
    intro p g
    exact ⟨p.cut i,Plan.sameCut p ((k z p g).trans (Iio_subset_Iio l))⟩
  refine ⟨i,?_⟩
  funext a x b y
  rw [m]
  exact (hw ((a,x),(b,y))).symm.trans (π.bits (sub _))

end OmegaAD.CS
