import OmegaAD.Frame

noncomputable section
namespace OmegaAD.Pattern.Frame
open Continuum StationaryName Cardinal
variable {P : Type} [Preorder P] {p q r : P} (F : Frame P p)
    {a b c d i j k m : I}

abbrev At (q : P) (a i : I) := F.occ q a {i}

theorem pick (l : q ≤ p) (a : I) : ∃ r ≤ q, ∃ i, F.At r a i := by
  obtain ⟨r,k,t,h⟩ := F.total l a
  obtain ⟨i,rfl⟩ := F.singleton (k.trans l) h
  exact ⟨r,k,i,h⟩

theorem compare (l : q ≤ p) (e : Four a b c d)
    (ha : F.At q a i) (hb : F.At q b j) (hc : F.At q c k) (hd : F.At q d m) :
    Q (F.target q) a b c d ↔ Q F.base i j k m := by
  have h := F.four l e ha hb hc hd
  rw [Finset.union_assoc,Finset.union_assoc,Finset.singleton_union,Finset.singleton_union,Finset.singleton_union] at h
  exact h

theorem no_dup (l : q ≤ p) (ab : a < b) (ha : F.At q a i) (hb : F.At q b i) : False := by
  have small (x y z : I) : F.base {x,y,z} :=
    F.root.small _ (by simp) Finset.card_le_three
  cases oa : odd a <;> cases ob : odd b
  · let c := inc a
    let d := inc b
    obtain ⟨u,lu,x,hx⟩ := F.pick l c
    obtain ⟨v,lv,y,hy⟩ := F.pick (lu.trans l) d
    have L := lv.trans lu
    have f : Four a c b d := ⟨inc_higher _,gap ab (oa.trans ob.symm),inc_higher _⟩
    apply (F.rule (L.trans l)).eoeo f oa (by simp [c,oa]) ob (by simp [d,ob])
    apply (F.compare (L.trans l) f (F.down L ha) (F.down lv hx) (F.down L hb) hy).mpr
    simpa only [Q,Finset.insert_eq_of_mem (show i ∈ ({x,i,y} : S) by simp)] using small x i y
  · let c := inc b
    let d := inc c
    obtain ⟨u,lu,x,hx⟩ := F.pick l c
    obtain ⟨v,lv,y,hy⟩ := F.pick (lu.trans l) d
    have L := lv.trans lu
    have f : Four a b c d := ⟨ab,inc_higher _,inc_higher _⟩
    apply (F.rule (L.trans l)).eoeo f oa ob (by simp [c,ob]) (by simp [d,c,ob])
    apply (F.compare (L.trans l) f (F.down L ha) (F.down L hb) (F.down lv hx) hy).mpr
    simpa only [Q,Finset.insert_idem] using small i x y
  · obtain ⟨c,bc,oc⟩ := parity_late b false
    obtain ⟨d,cd,od⟩ := parity_late c false
    obtain ⟨u,lu,x,hx⟩ := F.pick l c
    obtain ⟨v,lv,y,hy⟩ := F.pick (lu.trans l) d
    have L := lv.trans lu
    have f : Four a b c d := ⟨ab,bc,cd⟩
    apply (F.rule (L.trans l)).oeee f oa ob oc od
    apply (F.compare (L.trans l) f (F.down L ha) (F.down L hb) (F.down lv hx) hy).mpr
    simpa only [Q,Finset.insert_idem] using small i x y
  · obtain ⟨c,ca,oc⟩ := odd_pre oa
    let d := inc a
    obtain ⟨u,lu,x,hx⟩ := F.pick l c
    obtain ⟨v,lv,y,hy⟩ := F.pick (lu.trans l) d
    have L := lv.trans lu
    have f : Four c a d b := ⟨ca,inc_higher _,gap ab (oa.trans ob.symm)⟩
    apply (F.rule (L.trans l)).eoeo f oc oa (by simp [d,oa]) ob
    apply (F.compare (L.trans l) f (F.down lv hx) (F.down L ha) hy (F.down L hb)).mpr
    simpa only [Q,Finset.insert_eq_of_mem (show i ∈ ({y,i} : S) by simp)] using small x y i

theorem inj (l : q ≤ p) (ha : F.At q a i) (hb : F.At q b i) : a = b :=
  le_antisymm (le_of_not_gt fun e => F.no_dup l e hb ha)
    (le_of_not_gt fun e => F.no_dup l e ha hb)

theorem above (cp : ClosurePoints ℵ₁ P) (l : q ≤ p) (a i : I) (x : Bool) :
    ∃ r ≤ q, ∃ b > a, odd b = x ∧ ∃ j > i, F.At r b j := by
  let D (_ : Unit) (j b : I) (r : P) := r ≤ p ∧ F.At r b j
  obtain ⟨v,k,t,e,h⟩ := cp Unit (by rw [mk_fintype]; simp) D (by
      rintro _ _ _ _ _ _ ⟨g,w⟩ ⟨_,u⟩ ⟨z,r,s⟩
      exact F.inj (r.trans g) (F.down r w) (F.down s u)) q (max a i)
  obtain ⟨b,tb,ob⟩ := parity_late t x
  obtain ⟨r,m,j,g⟩ := F.pick (k.trans l) b
  refine ⟨r,m.trans k,b,(max_lt_iff.mp e).1.trans tb,ob,j,?_,g⟩
  exact lt_of_not_ge fun y => tb.not_ge (h () j (y.trans_lt (max_lt_iff.mp e).2)
    b r m ⟨m.trans (k.trans l),g⟩).le
end OmegaAD.Pattern.Frame
