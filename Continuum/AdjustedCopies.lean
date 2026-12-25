import Continuum.FreeGroups

/-! # Restricting a copy on the adjusted domain to an arbitrary named presentation -/

noncomputable section
namespace Continuum.Preparation.Batch.Arrays
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Prescribe SmallName Test
open BooleanTest.Game (left_at right_at pick_at)
variable {P R V I J X Y : Type} [Preorder P] [Preorder R] {p q : P}
    {ρ : Projection R P} {m : ℕ} {L : LabelsAt P V}

open Exclusion

theorem embedCopy {D A : Type} {pat : Triples A} {edge : D → D → D → Value P}
    {color : D → Mu → Value P} (f : I ↪ D)
    (h : CopyAt pat (fun a b w => edge (f a) (f b) (f w)) (color ∘ f) p) :
    CopyAt pat edge color p := by
  classical
  obtain ⟨v,g,t,agree,inj,hits⟩ := h
  let u (a : A) (k : D) : Value P :=
    if e : ∃ i, f i = k then g a e.choose else ⊥
  have eq (a : A) (i : I) : u a (f i) = g a i := by
    have hi : ∃ j, f j = f i := ⟨i,rfl⟩
    simp only [u,dite_eq_left hi,f.injective hi.choose_spec]
  have back {a : A} {k : D} {r : P} (hk : (u a k).atCond r) :
      ∃ i, f i = k ∧ (g a i).atCond r := by
    unfold u at hk
    split at hk
    · rename_i e
      exact ⟨_,e.choose_spec,hk⟩
    · exact False.elim hk
  refine ⟨v,u,?_,?_,?_,?_⟩
  · intro a
    apply (some_at ..).mpr
    intro r rp
    obtain ⟨s,sr,i,hi⟩ := (some_at ..).mp (t a) r rp
    exact ⟨s,sr,f i,by rwa [eq]⟩
  · intro a k r rp hk
    obtain ⟨i,rfl,hi⟩ := back hk
    exact agree a i r rp hi
  · intro a b i k r rp ha hb
    obtain ⟨l,rfl,hl⟩ := back ha
    obtain ⟨m,rfl,hm⟩ := back hb
    exact (inj _ _ _ _ _ rp hl hm).trans f.injective.eq_iff.symm
  · intro a b w i k l r rp e ha hb hw
    obtain ⟨i',rfl,hi⟩ := back ha
    obtain ⟨k',rfl,hk⟩ := back hb
    obtain ⟨l',rfl,hl⟩ := back hw
    exact hits _ _ _ _ _ _ _ rp e hi hk hl

open Language Source Presentation Presented
variable {u : Seq} {r : P}
namespace CopyName

variable {F : PermutationAt p}
    {low : Domain → Domain → Domain → Value P} {color : Domain → Mu → Value P}

/-- Local graph of the composed embedding. Its value must work for
all finite traces left possible by the condition. -/
def decideImage (F : PermutationAt p) (g : Vertex u → Domain → Value P)
    (a : ℕ) (i : Domain) (q : P) :=
  ∀ e, F.Traces q e → ∃ x, serial (word u e) x = a ∧ (g (embed u e x) i).atCond q

variable {g : Vertex u → Domain → Value P}

theorem decision {a : ℕ} {i : Domain} (h : (close (decideImage F g a i)).atCond q)
    (rq : r ≤ q) : ∃ t ≤ r, decideImage F g a i t := h _ rq

theorem keep {a : ℕ} {i : Domain} (d : decideImage F g a i q) (rq : r ≤ q) :
    decideImage F g a i r := by
  intro e t
  obtain ⟨x,h,v⟩ := d _ (t.weaken rq)
  exact ⟨x,h,Value.down _ rq v⟩

theorem compose (F : PermutationAt p) (rp : r ≤ p) (h : CopyAt (K u) low color r) :
    CopyName u F low color r := by
  obtain ⟨v,g,total,same,inj,edge⟩ := h
  refine ⟨v,fun a i => close (decideImage F g a i),?_,?_,?_,?_⟩
  · intro a q qr live
    apply (some_at ..).mpr
    intro t tq
    obtain ⟨s,st,fix⟩ := fix_node F (tq.trans (qr.trans rp)) u (depth a)
    obtain ⟨e,he⟩ := F.trace (st.trans (tq.trans (qr.trans rp)))
    obtain ⟨x,hx⟩ := live e (he.weaken (st.trans tq))
    obtain ⟨w,ws,i,hg⟩ := (some_at ..).mp (total (embed u e x)) s (st.trans (tq.trans qr))
    refine ⟨w,ws.trans st,i,?_⟩
    intro z zw
    refine ⟨z,le_rfl,?_⟩
    intro f hf
    obtain ⟨y,hy⟩ := live f (hf.weaken (zw.trans (ws.trans (st.trans tq))))
    have eq := Presented.compare u (x := x) (y := y) (hx.trans hy.symm)
      (by rw [hx]; exact fix e f he (hf.weaken (zw.trans ws)))
    exact ⟨y,hy,by rw [← eq]; exact Value.down _ zw hg⟩
  · intro a i q qr d
    apply Value.regular
    intro s sq
    obtain ⟨t,ts,h⟩ := decision d sq
    have tr := ts.trans (sq.trans qr)
    obtain ⟨e,he⟩ := F.trace (tr.trans rp)
    obtain ⟨x,_,v⟩ := h e he
    exact ⟨t,ts,same _ _ _ tr v⟩
  · intro a b i k q qr da db
    obtain ⟨s,sq,ha⟩ := decision da le_rfl
    obtain ⟨t,ts,hb⟩ := decision db sq
    have tr := ts.trans (sq.trans qr)
    obtain ⟨e,he⟩ := F.trace (tr.trans rp)
    obtain ⟨x,hx,vx⟩ := keep ha ts e he
    obtain ⟨y,hy,vy⟩ := hb e he
    rw [← hx,← hy,(Source.injective _).eq_iff,← inj _ _ _ _ _ tr vx vy,
      (Presented.injective u e).eq_iff]
  · intro a b c i j k q qr link da db dc
    apply Value.regular
    intro z zq
    obtain ⟨s,sz,ha⟩ := decision da zq
    obtain ⟨t,ts,hb⟩ := decision db (sz.trans zq)
    obtain ⟨w,wt,hc⟩ := decision dc (ts.trans (sz.trans zq))
    have wq := wt.trans (ts.trans (sz.trans zq))
    have wr := wq.trans qr
    obtain ⟨e,he⟩ := F.trace (wr.trans rp)
    obtain ⟨x,hx,vx⟩ := keep ha (wt.trans ts) e he
    obtain ⟨y,hy,vy⟩ := keep hb wt e he
    obtain ⟨z₀,hd,vd⟩ := hc e he
    obtain ⟨x',y',d',ex,ey,ed,h⟩ := (edge_iff _ _ _ _).mpr (link e (he.weaken wq))
    obtain rfl := Source.injective _ (ex.trans hx.symm)
    obtain rfl := Source.injective _ (ey.trans hy.symm)
    obtain rfl := Source.injective _ (ed.trans hd.symm)
    exact ⟨w,wt.trans (ts.trans sz),edge _ _ _ _ _ _ _ wr (Presented.maps u e h) vx vy vd⟩
end CopyName

end Continuum.Preparation.Batch.Arrays
end
