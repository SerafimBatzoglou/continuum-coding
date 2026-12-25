module

public import Continuum.PresentationMap

/-! # Restricting a Boolean monochromatic copy to a new presentation -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest
open Value SmallName Language Source Presentation Presented

variable {P : Type} [Preorder P] {p q r : P} {u : Seq}

/-- The source vertices are the natural labels of §3. A label is
required precisely on the part where it is active. -/
def Live (u : Seq) (F : PermutationAt p) (a : ℕ) (q : P) :=
  ∀ e, F.Traces q e → Block.Active (serial (word u e)) a

def Linked (u : Seq) (F : PermutationAt p) (a b c : ℕ) (q : P) :=
  ∀ e, F.Traces q e → Rule (word u e) a b c

def NamedCopy (u : Seq) (F : PermutationAt p) (low : Kappa → Kappa → Kappa → Value P)
    (color : Kappa → Mu → Value P) (r : P) : Prop :=
  ∃ (v : Mu) (f : ℕ → Kappa → Value P),
    (∀ a q, q ≤ r → Live u F a q → (⨆ i, f a i).atCond q) ∧
    (∀ a i q, q ≤ r → (f a i).atCond q → (color i v).atCond q) ∧
    (∀ a b i k q, q ≤ r → (f a i).atCond q → (f b k).atCond q → (a = b ↔ i = k)) ∧
    ∀ a b c i j k q, q ≤ r → Linked u F a b c q →
      (f a i).atCond q → (f b j).atCond q → (f c k).atCond q → (low i j k).atCond q

namespace NamedCopy

variable {F : PermutationAt p}
    {low : Kappa → Kappa → Kappa → Value P} {color : Kappa → Mu → Value P}

/-- Local graph of the composed embedding. Its value must work for
all finite traces left possible by the condition. -/
def decideImage (F : PermutationAt p) (g : Vertex u → Kappa → Value P)
    (a : ℕ) (i : Kappa) (q : P) :=
  ∀ e, F.Traces q e → ∃ x, serial (word u e) x = a ∧ (g (embed u e x) i).atCond q

variable {g : Vertex u → Kappa → Value P}

theorem decision {a : ℕ} {i : Kappa} (h : (close (decideImage F g a i)).atCond q)
    (rq : r ≤ q) : ∃ t ≤ r, decideImage F g a i t := h _ rq

theorem keep {a : ℕ} {i : Kappa} (d : decideImage F g a i q) (rq : r ≤ q) :
    decideImage F g a i r := by
  intro e t
  obtain ⟨x,h,v⟩ := d _ (t.weaken rq)
  exact ⟨x,h,Value.down _ rq v⟩

theorem compose (F : PermutationAt p) (rp : r ≤ p) (h : CopyAt (K u) low color r) :
    NamedCopy u F low color r := by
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
    exact ⟨w,wt.trans (ts.trans sz),edge _ _ _ _ _ _ _ wr (maps u e h) vx vy vd⟩

theorem constant {e : Equiv.Perm ℕ} {c : Kappa → Mu}
    (h : NamedCopy u (PermutationAt.constant p e) low
      (fun i v => Value.const P (c i = v)) r) :
    MonoAt (pattern (word u e)) low c r := by
  obtain ⟨v,g,total,same,inj,edge⟩ := h
  refine ⟨g ∘ serial _,?_,?_,?_⟩
  · intro x
    apply total _ r le_rfl
    intro f hf
    obtain rfl := PermutationAt.constant_unique hf
    exact ⟨x,rfl⟩
  · intro x y i k q qr hx hy
    exact ⟨(Source.injective _).eq_iff.symm.trans (inj _ _ _ _ _ qr hx hy),
      (show c i = v from same _ _ _ qr hx).trans (show c k = v from same _ _ _ qr hy).symm⟩
  · intro x y z i j k q qr h hx hy hz
    refine edge _ _ _ _ _ _ _ qr ?_ hx hy hz
    intro f hf
    obtain rfl := PermutationAt.constant_unique hf
    exact (edge_iff _ _ _ _).mp ⟨_,_,_,rfl,rfl,rfl,h⟩

end NamedCopy
end Continuum.BooleanTest
end
