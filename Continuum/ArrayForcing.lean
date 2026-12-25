import Continuum.ArraySets

/-! # Realizing all requests, including named position sets -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.A.ArrayName.Full
open Cardinal Set Value SmallName SmallName.Coordinates BooleanTest.Eval
open BooleanTest.Game (pick_at)
open BooleanTest.Truth (join)
open BooleanTest.Full (vertices colors)

variable {B : Set Mu} {P : Type} [Preorder P] {p q : P}

variable {z : ArrayName B P}

theorem array_of (h : z.Rich) : array z = ⊤ := by
  apply top_unique
  intro p _
  simp only [array,all_at,inf_at,imp_at,and_imp]
  refine ⟨fun v δ => by rw [h.total]; trivial,fun _ _ _ _ _ _ => h.function _ _ _ _ _,?_⟩
  intro v u ne
  apply Value.regular
  intro q _
  obtain ⟨r,l,δ,x,y,n,a,b⟩ := h.separate v u ne q
  exact ⟨r,l,pick_at δ (pick_at x (pick_at y ⟨n,a,b⟩))⟩

variable {L : ℕ → Value P} {f : Rows B P} {w : ℕ → Mu → Value P}

theorem realize_dense (h : z.Rich) (cl : ShortClosed ℵ₁ P)
    (vf : (valid L f).atCond p) (tw : (⨅ a, ⨆ d, w a d).atCond p) :
    ∃ r ≤ p, ∃ Y ν, (realizes z L f w Y ν).atCond r := by
  obtain ⟨q,l,S,e⟩ := Preparation.decide_subset regular_mu cl
    (mk_nat.trans_lt aleph0_lt_aleph_one) L p
  let F (i : Kappa) (k : S) := f i k.val
  simp only [valid,inf_at,all_at,imp_at,and_imp] at vf
  have tot (i) (k : S) : (⨆ v, F i k v).atCond q :=
    vf.1 i k q l ((e k q le_rfl).mpr k.property)
  have inj (r : P) (d : r ≤ q) (i j) (k m : S) (v u)
      (a : (F i k v).atCond r) (b : (F j m u).atCond r) : i = j ∧ k = m ↔ v = u := by
    rw [Subtype.ext_iff]
    exact vf.2.1 i j k m v u r (d.trans l) ((e k r d).mpr k.property)
      ((e m r d).mpr m.property) a b
  have tags (r : P) (d : r ≤ q) (i j) (k : S) (v u)
      (a : (F i k v).atCond r) (b : (F j k u).atCond r) : v.1 = u.1 :=
    vf.2.2 i j k v u r (d.trans l) ((e k r d).mpr k.property) a b
  obtain ⟨r,k,Y,v,ν,t,hit,word,same,fix⟩ :=
    h.rows S F q tot inj tags w ((all_at ..).mp (Value.down _ l tw))
  let g (a : ℕ) (i : Kappa) := Value.const P (Y a = i)
  refine ⟨r,k.trans l,g,ν,?_⟩
  simp only [realizes,inf_at,injection_at,all_at,imp_at]
  refine ⟨?_,?_,?_⟩
  · intro a b i j _ _ u v'
    change Y a = i at u
    change Y b = j at v'
    rw [← u,← v',Y.injective.eq_iff]
  · intro a
    apply pick_at (Y a)
    apply pick_at (t a)
    refine ⟨rfl,word a,?_⟩
    simp only [all_at,imp_at]
    intro i s b u
    let m : S := ⟨i,(e i s (b.trans k)).mp u⟩
    exact pick_at (v a m) ⟨Value.down _ b (hit a m),Value.down _ b (fix a m)⟩
  · intro i s b u δ
    let m : S := ⟨i,(e i s (b.trans k)).mp u⟩
    obtain ⟨y,hy,_⟩ := same 0 0 m δ δ.property
    apply pick_at y
    apply (all_at ..).mpr
    intro a
    obtain ⟨x,hx,gx⟩ := same 0 a m δ δ.property
    obtain rfl := h.function _ _ _ _ _ hy hx
    exact pick_at (Y a) (pick_at (v a m) ⟨rfl,Value.down _ b (hit a m),Value.down _ b gx⟩)

variable [Nonempty P]

theorem richSet_of (h : z.Rich) (cl : ShortClosed ℵ₁ P) : richSet z = ⊤ := by
  rw [richSet_eq,array_of h,top_inf_eq]
  apply top_unique
  intro p _
  simp only [all_at,challenge,binary_eq,imp_at,inf_at,and_imp]
  intro L f w q _ a b
  apply Value.regular
  intro r k
  obtain ⟨s,l,Y,ν,t⟩ := realize_dense (w := w) h cl (Value.down _ k a)
    ((all_at ..).mpr fun i => Value.down _ k (b i))
  exact ⟨s,l,pick_at Y (pick_at ν t)⟩


end Continuum.A.ArrayName.Full
end
