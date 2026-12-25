import Continuum.SetTest

/-! # Tree and cofinal branch witnesses in the Boolean set universe -/

noncomputable section
namespace Continuum.FiniteHeight.Tower.Full
open Value SmallName BooleanTest Iteration.Final Eval

variable {P : Type} [Preorder P] [Nonempty P] {p : P} {i : ℕ}

def points (P : Type) [Preorder P] [Nonempty P] (i : ℕ) :
    Coordinates P (Points i) := Coordinates.ord P (base i).ord

def three (P : Type) [Preorder P] [Nonempty P] : Coordinates P (Fin 3) :=
  ⟨fun k => (Coordinates.nat P).point k.val,fun {_ _ _} h =>
    Fin.ext ((Coordinates.nat P).apart h)⟩

def digit (P : Type) [Preorder P] [Nonempty P] : Coordinates P Bool :=
  ⟨fun b => (Coordinates.nat P).point b.toNat,
    fun {a b _} h => by
      have eq : a.toNat = b.toNat := (Coordinates.nat P).apart h
      cases a <;> cases b <;> simp_all⟩

def branch (Z : Eval.Bits i P) (f : Points i → Points i → Value P) :=
  (⨅ j, ⨆ x, f j x) ⊓
    ((⨅ j, ⨅ x, (f j x)ᶜ ⊔ Z 2 x j) ⊓
    ((⨅ j, ⨅ x, ⨅ y, (f j x ⊓ f j y)ᶜ ⊔ Value.const P (x = y)) ⊓
      ⨅ j, ⨅ k, ⨅ _ : j < k, ⨅ x, ⨅ y, (f j x ⊓ f k y)ᶜ ⊔ Z 1 x y))

omit [Nonempty P] in
theorem branch_iff (Z : Eval.Bits i P) :
    (∃ f, (branch Z f).atCond p) ↔ Nonempty (Through Z p) := by
  simp only [branch,inf_at,all_at,imp_at,and_imp]
  constructor
  · rintro ⟨f,total,level,one,pred⟩
    refine ⟨⟨fun j x q => q ≤ p ∧ (f j x).atCond q,fun h => h.1,?_,
      fun h => level _ _ _ h.1 h.2,?_,?_⟩⟩
    · intro j q l
      obtain ⟨r,k,x,g⟩ := (some_at ..).mp (total j) q l
      exact ⟨r,k,x,k.trans l,g⟩
    · rintro j x y q r a b ⟨s,d,e⟩
      exact one j x y s (d.trans a.1) (Value.down _ d a.2) (Value.down _ e b.2)
    · intro j k x y q r lt a b s d e
      exact pred j k lt x y s (d.trans a.1) (Value.down _ d a.2) (Value.down _ e b.2)
  · rintro ⟨D⟩
    let f (j x) := ⨆ q : {q | D.D j x q}, cone q.val
    have hit (j x q) (h : (f j x).atCond q) (r) (l : r ≤ q) :
        ∃ s ≤ r, ∃ a, s ≤ a ∧ D.D j x a := by
      obtain ⟨v,d,a,b⟩ := (some_at ..).mp h r l
      obtain ⟨s,k,t⟩ := b v le_rfl
      exact ⟨s,k.trans d,a.val,t,a.property⟩
    refine ⟨f,?_,?_,?_,?_⟩
    · intro j
      apply (some_at ..).mpr
      intro r l
      obtain ⟨s,k,x,m⟩ := D.dense j r l
      exact ⟨s,k,x,le_cone.mp (le_iSup (fun q : {q | D.D j x q} => cone q.val) ⟨s,m⟩)⟩
    · intro j x q _ h
      apply Value.regular
      intro r l
      obtain ⟨s,k,a,t,d⟩ := hit j x q h r l
      exact ⟨s,k,Value.down _ t (D.level d)⟩
    · intro j x y q _ h g
      obtain ⟨s,k,a,t,d⟩ := hit j x q h q le_rfl
      obtain ⟨r,u,b,v,e⟩ := hit j y q g s k
      exact D.unique d e ⟨r,u.trans t,v⟩
    · intro j k lt x y q _ h g
      apply Value.regular
      intro r l
      obtain ⟨s,m,a,t,d⟩ := hit j x q h r l
      obtain ⟨w,u,b,v,e⟩ := hit k y q g s (m.trans l)
      exact ⟨w,u.trans m,D.coherent lt d e w (u.trans t) v⟩


def valid (Z : Eval.Bits i P) :=
  (⨅ x, ⨅ v, reads (Z 0 x v)
    (lit (Value.const P (Continuum.Index.rank v = 0) ⊓ ⨆ j, Z 2 x j))) ⊓
  ((⨅ j, ⨆ x, Z 2 x j) ⊓
  ((⨅ j, ⨅ k, ⨅ x, (Z 2 x j ⊓ Z 2 x k)ᶜ ⊔ Value.const P (j = k)) ⊓
  ((⨅ x, ⨅ y, (Z 1 x y)ᶜ ⊔
    ⨆ j, ⨆ k, (Z 2 x j ⊓ Z 2 y k) ⊓ Value.const P (j < k)) ⊓
  ((⨅ x, ⨅ y, ⨅ z, (Z 1 x y ⊓ Z 1 y z)ᶜ ⊔ Z 1 x z) ⊓
  ((⨅ j, ⨅ k, ⨅ y, ⨅ _ : j < k, (Z 2 y k)ᶜ ⊔ ⨆ x, Z 2 x j ⊓ Z 1 x y) ⊓
  ((⨅ j, ⨅ x, ⨅ y, ⨅ z, ((Z 2 x j ⊓ Z 1 x z) ⊓ (Z 2 y j ⊓ Z 1 y z))ᶜ ⊔
    Value.const P (x = y)) ⊓
   (⨅ x, ⨅ y, ⨅ z, (Z 1 x z ⊓ Z 1 y z)ᶜ ⊔
    (Value.const P (x = y) ⊔ (Z 1 x y ⊔ Z 1 y x)))))))))

omit [Nonempty P] in
theorem valid_iff (Z : Eval.Bits i P) : (valid Z).atCond p ↔ Proper Z p := by
  simp only [valid,inf_at,all_at,imp_at,reads_iff,Same,and_imp]
  constructor
  · rintro ⟨u,o,d,t,r,a,b,c⟩
    refine ⟨fun q l x v => u x v q l,o,fun q l j k x => d j k x q l,
      ?_,fun q l x y z => r x y z q l,fun q l j k y lt => a j k y lt q l,
      fun q l j x y z => b j x y z q l,?_⟩
    · intro q l x y h s k
      obtain ⟨v,m,j,g⟩ := (some_at ..).mp (t x y q l h) s k
      obtain ⟨w,n,i,⟨e,f⟩,lt⟩ := (some_at ..).mp g v le_rfl
      exact ⟨w,n.trans m,j,i,e,f,lt⟩
    · intro q l x y z h g
      by_cases e : x = y
      · exact Or.inl e
      right
      apply Value.regular
      intro s k
      obtain ⟨v,m,j⟩ := c x y z q l h g s k
      exact ⟨v,m,j.resolve_left e⟩
  · intro h
    refine ⟨fun x v q l => h.unary q l x v,h.onto,fun j k x q l => h.disjoint q l j k x,
      ?_,fun x y z q l => h.trans q l x y z,fun j k y lt q l => h.previous q l j k y lt,
      fun j x y z q l => h.unique q l j x y z,?_⟩
    · intro x y q l e
      apply (some_at ..).mpr
      intro r k
      obtain ⟨v,m,j,a,b,c,d⟩ := h.typed q l x y e r k
      exact ⟨v,m,j,(some_at ..).mpr fun w n =>
        ⟨w,le_rfl,a,⟨Value.down _ n b,Value.down _ n c⟩,d⟩⟩
    · intro x y z q l e f
      rcases h.linear q l x y z e f with g|g
      · exact fun r _ => ⟨r,le_rfl,Or.inl g⟩
      · exact fun r k => ⟨r,le_rfl,Or.inr (Value.down _ k g)⟩



def request (R : Requests i P) : Value P :=
  (three P).ternary (points P i) (points P i) fun Z =>
    (points P i).binary (points P i) fun f =>
      valid Z ⊓ (branch Z f ⊓ ⨅ k, ⨅ u, ⨅ v, reads (Z k u v) (R k u v))

theorem request_eq (R : Requests i P) :
    request R = ask R := by
  apply Value.ext
  intro p
  simp only [request,Coordinates.ternary_eq,Coordinates.binary_eq,some_at]
  constructor
  · intro h q l
    obtain ⟨r,k,Z,w⟩ := h q l
    obtain ⟨s,d,f,v,b,a⟩ := w r le_rfl
    exact ⟨s,d.trans k,Z,(valid_iff Z).mp v,(branch_iff Z).mp ⟨f,b⟩,
      by simpa only [all_at] using a⟩
  · intro h q l
    obtain ⟨r,k,Z,v,b,a⟩ := h q l
    obtain ⟨f,bf⟩ := (branch_iff Z).mpr b
    have hit : (valid Z ⊓ (branch Z f ⊓ ⨅ j, ⨅ u, ⨅ w, reads (Z j u w) (R j u w))).atCond r :=
      ⟨(valid_iff Z).mpr v,bf,by simpa only [all_at] using a⟩
    exact ⟨r,k,Z,fun s d => ⟨s,le_rfl,f,Value.down _ d hit⟩⟩


end Continuum.FiniteHeight.Tower.Full
end
