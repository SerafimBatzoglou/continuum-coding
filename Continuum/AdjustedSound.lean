import Continuum.AdjustedRefutation

/-! # Soundness of omission certificates against arbitrary names on the adjusted domain -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Adjusted.Game
open Cardinal Value SmallName SmallName.Internal BooleanTest
open Preparation.Batch (width height infinite height_le FunctionAt)
open Preparation.Batch.Arrays (Domain edgesAt)
open Preparation.Batch.Arrays.Eval (coloring coloring_at avoids embedding ordinalTest)
open BooleanTest.Eval (active edge injection_at orderName)
open BooleanTest.Game (Positions Replies Play Clear left_at right_at pick_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q : P}
    {t : ℕ → Value P} {L : Domain → Domain → Domain → Value P} {c : Domain → Mu → Value P}

variable {v : Mu} {f : ℕ → Domain → Value P} {F G S : Obj P}

structure Copy (t : ℕ → Value P) (L : Domain → Domain → Domain → Value P)
    (c : Domain → Mu → Value P) (v : Mu) (f : ℕ → Domain → Value P) (p : P) : Prop where
  total : ∀ i q, q ≤ p → (active t i).atCond q → (⨆ a, f i a).atCond q
  same : ∀ i a q, q ≤ p → (f i a).atCond q → (c a v).atCond q
  inj : ∀ i j a b q, q ≤ p → (f i a).atCond q → (f j b).atCond q → (i = j ↔ a = b)
  good : ∀ i j k a b d q, q ≤ p → (edge t i j k).atCond q →
    (f i a).atCond q → (f j b).atCond q → (f k d).atCond q → (L a b d).atCond q

omit [Nonempty P] in
theorem copy_of (h : (embedding t L c v f).atCond p) : Copy t L c v f p := by
  simp only [embedding,inf_at,all_at,imp_at,injection_at,and_imp] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩

def Fits (f : ℕ → Domain → Value P) (F : Obj P) (p : P) :=
  ∀ i a q, q ≤ p → (has F i a).atCond q → (f i a).atCond q

theorem Fits.down (h : Fits f F p) (l : q ≤ p) : Fits f F q :=
  fun i a r k => h i a r (k.trans l)

theorem Fits.subst (h : Fits f F p) (e : (F =ᴮ G).atCond p) : Fits f G p :=
  fun i a r k m => h i a r k (mem_subst (eq_refl _ _) (eq_flip (Value.down _ k e)) m)

theorem Fits.reply (h : Fits f F p) {i : ℕ} {a : Domain} (m : (f i a).atCond p)
    (b : (submove F i a G).atCond p) : Fits f G p := by
  intro j d q l y
  have a' := (imp_at ..).mp ((all_at ..).mp ((all_at ..).mp b j) d) q l y
  apply Value.regular
  intro r k
  obtain ⟨z,t,old|new⟩ := a' r k
  · exact ⟨z,t,h _ _ z (t.trans (k.trans l)) old⟩
  · change j = i ∧ d = a at new
    rw [new.1,new.2]
    exact ⟨z,t,Value.down _ (t.trans (k.trans l)) m⟩

theorem Copy.no_conflict (E : Copy t L c v f p) (col : FunctionAt c p)
    (l : q ≤ p) (a : Fits f F q) : ¬ (conflict c F).atCond q := by
  intro h
  obtain ⟨u,k,i,m⟩ := (some_at ..).mp h q le_rfl
  obtain ⟨s,d,j,g⟩ := (some_at ..).mp m u le_rfl
  obtain ⟨w,b,x,r⟩ := (some_at ..).mp g s le_rfl
  obtain ⟨z,e,y,o,t',bad⟩ := (some_at ..).mp r w le_rfl
  have zq := e.trans (b.trans (d.trans k))
  have zp := zq.trans l
  have fi := a i x z zq o
  have fj := a j y z zq t'
  obtain ⟨r,j',hit|hit⟩ := bad z le_rfl
  · exact hit.1 ((E.inj _ _ _ _ z zp fi fj).mpr hit.2)
  obtain ⟨s,g',v',on,off⟩ := (some_at ..).mp hit r le_rfl
  have sz := g'.trans j'
  have eq := col.single s (sz.trans zp) x v' v on (Value.down _ sz (E.same i x z zp fi))
  subst v'
  exact off s le_rfl (Value.down _ sz (E.same j y z zp fj))

theorem Copy.no_failure (E : Copy t L c v f p) (l : q ≤ p) (a : Fits f F q) :
    ¬ (failure t L F).atCond q := by
  intro h
  obtain ⟨u,d,i,m⟩ := (some_at ..).mp h q le_rfl
  obtain ⟨s,b,j,g⟩ := (some_at ..).mp m u le_rfl
  obtain ⟨w,y,k,r⟩ := (some_at ..).mp g s le_rfl
  obtain ⟨z,e,a',o⟩ := (some_at ..).mp r w le_rfl
  obtain ⟨r',f',b',o'⟩ := (some_at ..).mp o z le_rfl
  obtain ⟨s',g',c',mi,mj,mk,edge,off⟩ := (some_at ..).mp o' r' le_rfl
  have sq := g'.trans (f'.trans (e.trans (y.trans (b.trans d))))
  exact off s' le_rfl (E.good i j k a' b' c' s' (sq.trans l) edge
    (a _ _ s' sq mi) (a _ _ s' sq mj) (a _ _ s' sq mk))

/-- The induction is on the name of the label. A smaller label need
only be locally equal to a raw child of the current name. -/
theorem Copy.no_label (E : Copy t L c v f p) (col : FunctionAt c p)
    (valid : (moves t L c S).atCond p) (x : Obj P)
    (l : q ≤ p) (a : Fits f F q) (h : (link S F x).atCond q) : False := by
  induction x generalizing F q with
  | mk I g b ih =>
    let x : Obj P := .mk I g b
    have good := (imp_at ..).mp ((all_at ..).mp valid (bSet.pair F x)) q l h
    obtain ⟨s,d,G,m⟩ := (some_at ..).mp good q le_rfl
    obtain ⟨r,k,y,e,mv⟩ := (some_at ..).mp m s le_rfl
    obtain ⟨eq,ex⟩ := pair_eq e
    have fit := (a.down (k.trans d)).subst eq
    have rp := k.trans (d.trans l)
    obtain ⟨u,j,clash|more⟩ := mv r le_rfl
    · exact E.no_conflict col (j.trans rp) (fit.down j) clash
    obtain ⟨w,n,bad|ask⟩ := more u le_rfl
    · exact E.no_failure (n.trans (j.trans rp)) (fit.down (n.trans j)) bad
    obtain ⟨z,o,i,on,all⟩ := (some_at ..).mp ask w le_rfl
    have zr := o.trans (n.trans j)
    obtain ⟨u',j',i',m'⟩ := (some_at ..).mp (E.total i z (zr.trans rp) on) z le_rfl
    obtain ⟨w',n',H,h'⟩ := (some_at ..).mp ((all_at ..).mp all i') u' j'
    obtain ⟨s',d',y',link',smaller,sub⟩ := (some_at ..).mp h' w' le_rfl
    have sr := d'.trans (n'.trans (j'.trans zr))
    have child := (fit.down sr).reply (Value.down _ (d'.trans n') m') sub
    have mem := mem_subst (eq_refl _ _) (eq_flip (Value.down _ sr ex)) smaller
    obtain ⟨z',o',idx,_,raw⟩ := (raw_member ..).mp mem s' le_rfl
    exact ih idx (o'.trans (sr.trans rp)) (child.down o')
      (mem_subst (pair_of_eq (eq_refl _ _) raw) (eq_refl _ _) (Value.down _ o' link'))

theorem sound (col : FunctionAt c p) (h : (witness t L c).atCond p) :
    (avoids t L c).atCond p := by
  intro q l m
  obtain ⟨s,d,v,g⟩ := (some_at ..).mp m q le_rfl
  obtain ⟨r,k,f,e⟩ := (some_at ..).mp g s le_rfl
  obtain ⟨u,j,S,a,b⟩ := (some_at ..).mp h r (k.trans (d.trans l))
  obtain ⟨w,n,F,a'⟩ := (some_at ..).mp a u le_rfl
  obtain ⟨z,o,x,link',empty⟩ := (some_at ..).mp a' w le_rfl
  have zr := o.trans (n.trans j)
  have colors : FunctionAt c z := (coloring_at ..).mp (Value.down _ (zr.trans
    (k.trans (d.trans l))) ((coloring_at ..).mpr col))
  have fit : Fits f F.val z :=
    fun i a _ le h => False.elim (((all_at ..).mp ((all_at ..).mp empty i) a) _ le h)
  exact (copy_of (Value.down _ zr e)).no_label colors (Value.down _ (o.trans n) b) x.val
    le_rfl fit link'

theorem omission_eq (cap : CollectsAt (width 2) P) :
    coloring c ⊓ witness t L c = coloring c ⊓ avoids t L c := by
  apply Value.ext
  intro p
  rw [inf_at,inf_at,coloring_at]
  exact and_congr_right fun col => ⟨sound col,complete cap col⟩

end Continuum.Adjusted.Game
end
