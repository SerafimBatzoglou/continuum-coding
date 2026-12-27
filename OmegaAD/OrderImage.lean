import OmegaAD.ParityImage

noncomputable section
namespace OmegaAD.Pattern.Frame
open Continuum StationaryName Cardinal
variable {P : Type} [Preorder P] {p q r : P} (F : Frame P p)
    {a b c d i j k m : I}

theorem ordered_diff (cp : ClosurePoints ℵ₁ P) (l : q ≤ p) (ab : a < b)
    (ne : odd a ≠ odd b) (ha : F.At q a i) (hb : F.At q b j) : i < j := by
  have neq : j ≠ i := by rintro rfl; exact ab.ne (F.inj l ha hb)
  refine lt_of_not_ge fun rev => ?_
  have ji := rev.lt_of_ne neq
  obtain ⟨s,e,u,bu,ou,v,iv,hu⟩ := F.above cp l b i false
  obtain ⟨t,h,w,uw,ow,z,vz,hw⟩ := F.above cp (e.trans l) u v true
  have A := h.trans e
  have L := A.trans l
  have oi := F.parity cp l ha
  have oj := F.parity cp l hb
  have ov := (F.parity cp (e.trans l) hu).trans ou
  have oz := (F.parity cp L hw).trans ow
  have f : Four a b u w := ⟨ab,bu,uw⟩
  have g : Four j i v z := ⟨ji,iv,vz⟩
  have B := F.compare L f (F.down A ha) (F.down A hb) (F.down h hu) hw
  have eq : Q F.base i j v z ↔ Q F.base j i v z := by
    unfold Q
    rw [Finset.insert_comm]
  have E := B.trans eq
  cases oa : odd a <;> cases ob : odd b
  · exact ne (oa.trans ob.symm)
  · exact (F.rule L).eoeo f oa ob ou ow
      (E.mpr (F.root.oeeo g (oj.trans ob) (oi.trans oa) ov oz))
  · exact F.root.eoeo g (oj.trans ob) (oi.trans oa) ov oz
      (E.mp ((F.rule L).oeeo f oa ob ou ow))
  · exact ne (oa.trans ob.symm)

theorem ordered (cp : ClosurePoints ℵ₁ P) (l : q ≤ p) (ab : a < b)
    (ha : F.At q a i) (hb : F.At q b j) : i < j := by
  by_cases h : odd a = odd b
  · obtain ⟨u,m,v,hv⟩ := F.pick l (inc a)
    have e : odd a ≠ odd (inc a) := by simp
    have g : odd (inc a) ≠ odd b := h ▸ e.symm
    exact (F.ordered_diff cp (m.trans l) (inc_higher a) e (F.down m ha) hv).trans
      (F.ordered_diff cp (m.trans l) (gap ab h) g hv (F.down m hb))
  · exact F.ordered_diff cp l ab h ha hb

theorem tail_oo (cp : ClosurePoints ℵ₁ P) (l : q ≤ p) (a i : I) :
    ∃ r ≤ q, ∃ b c j k, a < b ∧ b < c ∧ i < j ∧ j < k ∧
      odd b = true ∧ odd c = true ∧ F.At r b j ∧ F.At r c k := by
  obtain ⟨s,e,b,ab,ob,j,ij,hb⟩ := F.above cp l a i true
  obtain ⟨r,h,c,bc,oc,k,jk,hc⟩ := F.above cp (e.trans l) b j true
  exact ⟨r,h.trans e,b,c,j,k,ab,bc,ij,jk,ob,oc,F.down h hb,hc⟩

theorem start (cp : ClosurePoints ℵ₁ P) (l : q ≤ p) (ha : F.At q a i) :
    Start a ↔ Start i := by
  have oi := F.parity cp l ha
  cases oa : odd a with
  | true =>
    exact iff_of_false (fun h => Bool.false_ne_true (h.even.symm.trans oa))
      (fun h => Bool.false_ne_true (h.even.symm.trans (oi.trans oa)))
  | false =>
    obtain ⟨s,e,b,ab,ob,j,ij,hb⟩ := F.above cp l a i false
    obtain ⟨r,h,c,d,k,m,bc,cd,jk,km,oc,od,hc,hd⟩ := F.tail_oo cp (e.trans l) b j
    have A := h.trans e
    have L := A.trans l
    have f : Four a b c d := ⟨ab,bc,cd⟩
    have B := F.compare L f (F.down A ha) (F.down h hb) hc hd
    exact ((F.rule L).eeoo f oa ob oc od).symm.trans (B.trans
      (F.root.eeoo ⟨ij,jk,km⟩ (oi.trans oa) ((F.parity cp (e.trans l) hb).trans ob)
        ((F.parity cp L hc).trans oc) ((F.parity cp L hd).trans od)))

theorem succ (cp : ClosurePoints ℵ₁ P) (l : q ≤ p)
    (ha : F.At q a i) (hb : F.At q (inc a) j) : inc i = j := by
  obtain ⟨r,h,c,d,k,m,bc,cd,jk,km,oc,od,hc,hd⟩ := F.tail_oo cp l (inc a) j
  have L := h.trans l
  have f : Four a (inc a) c d := ⟨inc_higher a,bc,cd⟩
  have B := F.compare L f (F.down h ha) (F.down h hb) hc hd
  have ij := F.ordered cp l (inc_higher a) ha hb
  have e : odd a ≠ odd (inc a) := by simp
  have E : odd i ≠ odd j := by rw [F.parity cp l ha,F.parity cp l hb]; exact e
  exact (F.root.next ⟨ij,jk,km⟩ E ((F.parity cp L hc).trans oc)
    ((F.parity cp L hd).trans od)).mp (B.mp (((F.rule L).next f e oc od).mpr rfl))

theorem offset (cp : ClosurePoints ℵ₁ P) (l : q ≤ p) (ha : F.At q a i)
    (n : ℕ) : ∃ r ≤ q, F.At r (jump a n) (jump i n) := by
  induction n with
  | zero => exact ⟨q,le_rfl,ha⟩
  | succ n ih =>
    obtain ⟨s,e,hs⟩ := ih
    obtain ⟨r,h,j,hj⟩ := F.pick (e.trans l) (inc (jump a n))
    have eq := F.succ cp (h.trans (e.trans l)) (F.down h hs) hj
    exact ⟨r,h.trans e,by rw [jump_succ,jump_succ,eq]; exact hj⟩
end OmegaAD.Pattern.Frame
