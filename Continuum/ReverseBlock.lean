import Continuum.BlockValues

/-! # Extracting answers from a forced closed sentence -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open Iteration.Final Tower.Eval BooleanTest.Game

variable {P : Type} [Preorder P] [Nonempty P] {p q : P} {m n : ℕ}
    {F : Language.Matrix (Params m)}

theorem good_list (i : Fin m) (p : P) :
    ∃ l : Entry m P, (lists (levels P m i.succ) (levels P m i.castSucc) l.val).atCond p := by
  have small (j : Points (i.val+1)) : j.toOrd.val.card ≤ base i.val :=
    Ordinal.card_le_iff.mpr (by rw [FiniteHeight.succ]; exact j.toOrd.property)
  choose f sz t using fun j => inj_witness (aleph0_le_aleph _) (small j) p
  have big := FiniteHeight.mono (Nat.le_of_lt i.isLt)
  have bound : #(Points (i.val+1)) ≤ base m :=
    (mk_ord_toType _).le.trans (FiniteHeight.mono i.isLt)
  have pack : Packed (base m) (family f) := by
    apply Packed.of_family (aleph0_le_aleph _) _ bound
    intro j
    obtain ⟨I,b,w,u,z⟩ := sz j
    exact ⟨I,b.trans big,w,u,z⟩
  refine ⟨⟨_,pack⟩,(all_at ..).mpr fun y => (imp_at ..).mpr fun q l h =>
    (some_at ..).mpr ?_⟩
  change (y ∈ᴮ topSet P (i.val+1)).atCond q at h
  rw [top_family] at h
  intro r k
  obtain ⟨s,u,j,e⟩ := (family_mem ..).mp h r k
  exact ⟨s,u,f j,family_entry f j s,inj_subst (eq_flip e) (eq_refl _ _)
    (Value.down _ (u.trans (k.trans l)) (t j))⟩

def questions (l : Fin m → Entry m P) (a : Ask → Entry m P) : U m → Entry m P :=
  Sum.elim (fun i => ⟨_,levels_small i⟩) (Sum.elim l a)

theorem valid_questions (cap : Collects (base m) P) (a : Ask → Entry m P) (p : P) :
    ∃ l : Fin m → Entry m P, (valid (questions l a)).atCond p := by
  choose l h using fun i : Fin m => good_list i p
  refine ⟨l,?_⟩
  rw [valid,FiniteHeight.check,truth,inf_at,truth_omega (env (questions l a) fun _ => questions l a (.inl 0)) (cardSlot m 0) (aleph0_le_aleph _) cap
    (levels_small (m := m) 0),every_truth]
  constructor
  · change (levels P m 0 =ᴮ _).atCond p
    rw [levels,Fin.val_zero,base0,ord_aleph0]
    exact eq_refl _ _
  intro i
  rw [truth,truth_ordinal,truth,list_truth]
  exact ⟨(Internal.ordinal_iff ..).mpr (ground_ord _ _),
    mem_lt (ord_strictMono (FiniteHeight.strict (Nat.lt_succ_self _))) _,h i⟩



def Responds (F : Language.Matrix (Params m)) (p : P) : Prop :=
  ∀ a : Ask → Entry m P, dense p fun q => ∃ y : Reply → Entry m P,
    (conditions F (objects a) (objects y)).atCond q

theorem no_escape_of_levels (lev : FiniteLevels P) (m : ℕ) (f : Obj P) (p : P) :
    ¬ (escapeValue (levels P m) f).atCond p := by
  intro h
  obtain ⟨q,_,i,u⟩ := (some_at ..).mp h p le_rfl
  simp only [levels,Fin.val_succ,Fin.val_castSucc,← FiniteHeight.succ] at u
  exact lev.barrier _ (aleph0_le_aleph _) f q ((cover_iff ..).mp u)

theorem responds_of_levels (lev : FiniteLevels P) (cap : Collects (base m) P) (h : forcedAt p (overH m (sentence F))) : Responds F p := by
  unfold forcedAt Fol.forced_in at h
  rw [overH_levels lev cap,SmallName.domain,relative_truth,le_cone,all_at] at h
  intro a q l
  obtain ⟨b,hb⟩ := valid_questions cap a q
  let x := questions b a
  obtain ⟨r,k,t,e⟩ := trees cap x q
  obtain ⟨s,u,f,g⟩ := (some_at ..).mp (h t) r (k.trans l)
  let y : Reply → Entry m P := fun i => ⟨_,subtree (aleph0_le_aleph _) (f i).name⟩
  have v : (truth (sentence F).body (env x y)).atCond s := by
    apply truth_subst _ g
    rintro (i|i)
    · exact eq_flip (Value.down _ u (e i))
    · exact eq_refl _ _
  rw [body_value,theta_truth _ _ _ _ _ (show env x y ∘ cardSlot m = levels P m from rfl)] at v
  have bad : escapeValue (levels P m) (y .escape).val = ⊥ :=
    bot_unique fun j h => (no_escape_of_levels lev m _ j h).elim
  have ans := (imp_at ..).mp v s le_rfl (Value.down _ (u.trans k) hb)
  change (escapeValue (levels P m) (y .escape).val ⊔
    conditions F (objects a) (objects y)).atCond s at ans
  rw [bad,bot_sup_eq] at ans
  exact ⟨s,u.trans k,y,ans⟩



theorem responds (ccc : CCC P) (h : forcedAt p (overH m (sentence F))) : Responds F p :=
  responds_of_levels (finite_ccc ccc) (ccc.collects (aleph0_le_aleph _)) h

theorem Responds.unambiguous (h : Responds F p) (l : q ≤ p)
    (i x d w y e u : Entry m P)
    (a : (rowValue F i.val x.val d.val w.val).atCond q)
    (b : (rowValue F i.val y.val e.val u.val).atCond q) :
    (x.val =ᴮ y.val).atCond q := by
  apply Value.regular
  intro r k
  obtain ⟨s,v,_,t⟩ := h (ask x i x d w y e u x) r (k.trans l)
  exact ⟨s,v,((imp_at ..).mp t.2.2.2.1 s le_rfl
    ⟨Value.down _ (v.trans k) a,Value.down _ (v.trans k) b⟩).1⟩

theorem Responds.surjective (h : Responds F p) (cap : Collects (base m) P) (X : Points m → Value P) :
    dense p fun q => ∃ i : Index m, ∃ d w : Entry m P,
      (rowValue F (atOrd P m i).val (write X).val d.val w.val).atCond q := by
  intro q l
  obtain ⟨r,k,y,t⟩ := h (fun _ => write X) q l
  have row : (rowValue F (y .index).val (write X).val (y .e).val (y .u).val).atCond r :=
    (imp_at ..).mp t.2.2.1 r le_rfl (write_sub X r)
  obtain ⟨s,u,i,e⟩ := local_ord cap (y .index) row.1 r le_rfl
  refine ⟨s,u.trans k,i,y .e,y .u,(Internal.ordinal_iff ..).mpr (ground_ord _ _),
    write_sub X s,Value.down _ u row.2.2.1,?_⟩
  apply truth_subst _ (Value.down _ u row.2.2.2)
  rintro (j|(_|_|_|_))
  all_goals first | exact e | exact eq_refl _ _

end Continuum.FiniteHeight.Template.Boolean
end
