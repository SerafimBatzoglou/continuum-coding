import Continuum.CompositeIteration

/-! # Lifting compatibility over a prescribed first condition -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName BooleanTest Test Preparation Exclusion Tags LevelTree

variable {B : Set Mu} {X I J : Type} [LinearOrder I] {L : J → LevelTree ℵ₁}
    {e : ∀ j, Numbered (L j)} {pick : I × Bool ↪ J} {u : Set J}
    {D : Plan (groundTrees (WithCohen B X) e pick)}

variable {P R K : Type} [Preorder P] [Preorder R] [Preorder K]
    {π : Projection R P} {F : R → K}

def Packs (π : Projection R P) (F : R → K) : Prop :=
  ∀ {x y}, Compatible (F x) (F y) → ∀ a ≤ π.proj x, a ≤ π.proj y →
    ∃ r ≤ x, r ≤ y ∧ π.proj r ≤ a

theorem Packs.of_preserved (pack : Packs π F) (cc : PreservesCC ℵ₁ P K) :
    π.QuotientCC ℵ₁ := by
  intro p H active bad
  let Y (i : Mu) (k : K) := ⨆ x : {x // F x = k}, H i x.val
  obtain ⟨q,l,a,b⟩ := cc p Y (by
    rintro s sp i j ne k t m n co
    obtain ⟨r,rs,x,h⟩ := (some_at ..).mp m _ le_rfl
    obtain ⟨v,vr,y,g⟩ := (some_at ..).mp n _ rs
    obtain ⟨d,dv,dx⟩ := active r (rs.trans sp) i _ h _ vr
    obtain ⟨u,ud,uy⟩ := active v (vr.trans (rs.trans sp)) j _ g _ dv
    have compat : Compatible (F x.val) (F y.val) := by rw [x.property,y.property]; exact co
    obtain ⟨w,wx,wy,wu⟩ := pack compat u (ud.trans dx) uy
    have wv := wu.trans (ud.trans dv)
    have wr := wv.trans vr
    exact bad _ (wr.trans (rs.trans sp)) i j ne x.val y.val
      (Value.down _ wr h) (Value.down _ wv g) w wx wy (le_cone.mp le_rfl))
  exact ⟨q,l,a,fun r d i x h => b r d i (F x) (Game.pick_at ⟨x,rfl⟩ h)⟩



theorem Packs.quotient (pack : Packs π F) (cl : ShortClosed ℵ₁ P) (cc : ChainCondition ℵ₁ K) :
    π.QuotientCC ℵ₁ := pack.of_preserved (PreservesCC.closed regular_mu cl cc)

variable {S : Type} [Preorder S]

def forgetRight (π : Projection R P) (S : Type) [Preorder S] : Projection (R × S) P where
  proj a := π.proj a.1
  mono _ _ h := π.mono h.1
  lift r p h := by
    obtain ⟨w,l,k⟩ := π.lift r.1 p h
    exact ⟨(w,r.2),⟨l,le_rfl⟩,k⟩

theorem Packs.preserves {f : R × S → K} (pack : Packs (forgetRight π S) f)
    (cl : ShortClosed ℵ₁ P) (cc : ChainCondition ℵ₁ K) : PreservesCC ℵ₁ R S := by
  intro p H conflict
  by_contra! bad
  let E (a : Mu) (s : P) := ∃ i x r, a ≤ i ∧ r ≤ p ∧ s ≤ π.proj r ∧ (H i x).atCond r
  have dense (a : Mu) (q : P) (l : q ≤ π.proj p) : ∃ s ≤ q, E a s := by
    obtain ⟨t,tp,tq⟩ := π.lift _ _ l
    obtain ⟨r,h,i,x,m,b⟩ := bad t tp a
    exact ⟨π.proj r,(π.mono h).trans tq,i,x,r,b,h.trans tp,le_rfl,m⟩
  obtain ⟨q,dec,ok⟩ := cl.sequence _ E dense
  choose i x r l rp qr m using fun a => (ok a).2
  have co : IsCofinal (range i) := fun a => ⟨_,mem_range_self a,l a⟩
  have big := regular_mu.cof_eq.ge.trans (Order.cof_le co)
  choose g hg using fun a : range i => a.property
  obtain ⟨a,b,ne,c⟩ := cc.many (fun a => f (r (g a),x (g a))) big
  obtain ⟨k,u,v⟩ := dec.directed_ge (g a) (g b)
  have diff : i (g a) ≠ i (g b) := by rw [hg,hg]; exact fun e => ne (Subtype.ext e)
  obtain ⟨w,wa,wb,_⟩ := pack c (q k) (u.trans (qr _)) (v.trans (qr _))
  exact conflict _ (wa.1.trans (rp _)) _ _ diff _ _ (Value.down _ wa.1 (m _))
    (Value.down _ wb.1 (m _)) ⟨w.2,wa.2,wb.2⟩

theorem no_decisions (pres : PreservesCC ℵ₁ R S) {p : R}
    (bad : AntichainDecisions ℵ₁ p S) : False := by
  let H (i : Mu) (x : S) : Value R := close fun r => ∃ t, r ≤ t ∧ bad.D i x t
  obtain ⟨q,l,i,h⟩ := pres p H (by
    intro r _ i j ne x y u v
    obtain ⟨s,sr,t,st,m⟩ := u _ le_rfl
    obtain ⟨w,ws,z,wz,n⟩ := v _ sr
    exact bad.conflict ne m n ⟨w,ws.trans st,wz⟩)
  obtain ⟨r,d,x,m⟩ := bad.dense i q l
  exact (lt_irrefl i) (h _ d i x (fun s k => ⟨s,le_rfl,r,k,m⟩))

end Continuum.Iteration.Prescribe
end
