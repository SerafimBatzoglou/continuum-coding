import OmegaAD.Injective

/-! Thinning carried out below arbitrary conditions, including for new candidates. -/
noncomputable section
namespace OmegaAD.Pattern.Frame
open Continuum StationaryName Cardinal
variable {P : Type} [Preorder P] {p q r : P} (F : Frame P p)
    {a i : I} {x y : Bool}

def Often (q : P) (x y : Bool) : Prop :=
  ∀ r ≤ q, ∀ a i, ∃ s ≤ r, ∃ b > a, odd b = x ∧ ∃ j > i, odd j = y ∧ F.At s b j

theorem thin (cp : ClosurePoints ℵ₁ P) (l : q ≤ p) (x : Bool) :
    ∃ r ≤ q, ∃ y, F.Often r x y := by
  by_cases h : F.Often q x false
  · exact ⟨q,le_rfl,false,h⟩
  unfold Often at h
  push Not at h
  obtain ⟨r,e,a,i,h⟩ := h
  refine ⟨r,e,true,?_⟩
  intro t k b j
  obtain ⟨s,m,c,g,o,u,f,d⟩ := F.above cp (k.trans (e.trans l)) (max b a) (max j i) x
  obtain ⟨bc,ac⟩ := max_lt_iff.mp g
  obtain ⟨ju,iu⟩ := max_lt_iff.mp f
  refine ⟨s,m,c,bc,o,u,ju,?_,d⟩
  cases w : odd u
  · exact (h s (m.trans k) c ac o u iu w d).elim
  · rfl

theorem unique_colors (l : q ≤ p) (e : F.Often q false x) (o : F.Often q true y) :
    x = false ∧ y = true := by
  obtain ⟨s,h,a,_,oa,i,_,oi,ha⟩ := e q le_rfl (nat 0) (nat 0)
  obtain ⟨t,k,b,ab,ob,j,ij,oj,hb⟩ := o s h a i
  obtain ⟨u,m,c,bc,oc,v,jv,ov,hc⟩ := e t (k.trans h) b j
  obtain ⟨r,n,d,cd,od,w,vw,ow,hd⟩ := o u (m.trans (k.trans h)) c v
  have A := n.trans m
  have B := A.trans k
  have L := B.trans (h.trans l)
  have f : Four a b c d := ⟨ab,bc,cd⟩
  have g : Four i j v w := ⟨ij,jv,vw⟩
  have bad := mt (F.compare L f (F.down B ha) (F.down A hb) (F.down n hc) hd).mpr
    ((F.rule L).eoeo f oa ob oc od)
  have ne : x ≠ y := fun eq => bad (F.root.same g ((oi.trans eq).trans oj.symm)
    (oi.trans ov.symm) ((oi.trans eq).trans ow.symm))
  cases x <;> cases y
  · exact (ne rfl).elim
  · exact ⟨rfl,rfl⟩
  · exact (bad (F.root.oeoe g oi oj ov ow)).elim
  · exact (ne rfl).elim

theorem good (cp : ClosurePoints ℵ₁ P) (l : q ≤ p) :
    ∃ r ≤ q, ∀ x, F.Often r x x := by
  obtain ⟨s,h,x,he⟩ := F.thin cp l false
  obtain ⟨r,k,y,ho⟩ := F.thin cp (h.trans l) true
  have h' : F.Often r false x := fun t n => he t (n.trans k)
  obtain ⟨rfl,rfl⟩ := F.unique_colors (k.trans (h.trans l)) h' ho
  exact ⟨r,k.trans h,fun b => by cases b; exact h'; exact ho⟩

theorem parity (cp : ClosurePoints ℵ₁ P) (l : q ≤ p) (ha : F.At q a i) : odd i = odd a := by
  obtain ⟨s,h,o⟩ := F.good cp l
  obtain ⟨t,k,b,ab,ob,j,ij,oj,hb⟩ := o (odd i) s le_rfl (inc a) i
  obtain ⟨u,m,c,bc,oc,v,jv,ov,hc⟩ := o (odd i) t k b j
  obtain ⟨r,n,d,cd,od,w,vw,ow,hd⟩ := o (odd i) u (m.trans k) c v
  have A := n.trans m
  have B := A.trans k
  have C := B.trans h
  have L := C.trans l
  have f : Four a b c d := ⟨(inc_higher _).trans ab,bc,cd⟩
  have ok := (F.compare L f (F.down C ha) (F.down A hb) (F.down n hc) hd).mpr
    (F.root.same ⟨ij,jv,vw⟩ oj.symm ov.symm ow.symm)
  cases oi : odd i <;> cases oa : odd a
  · rfl
  · exact ((F.rule L).oeee f oa (ob.trans oi) (oc.trans oi) (od.trans oi) ok).elim
  · have ne : odd a ≠ odd b := by rw [oa,ob,oi]; decide
    exact (ab.ne (((F.rule L).next f ne (oc.trans oi) (od.trans oi)).mp ok)).elim
  · rfl
end OmegaAD.Pattern.Frame
