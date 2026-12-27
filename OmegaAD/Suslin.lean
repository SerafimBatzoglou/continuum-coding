import OmegaAD.High

/-! Recover both pair properties for arbitrary cofinal systems of
possibly new tuples from the actual universal membership tests. -/
noncomputable section
namespace OmegaAD.Tree
open Continuum Value Forcing Logic
variable {P : Type} [Preorder P] {p q : P} {n : ℕ}

def pack (D : I → Vec ℕ n → P → Prop) : Forcing.Name P :=
  fun i => ⨆ a, ⨆ x, const P (i = tuplePos a x) ⊓ close (D a x)

variable {D : I → Vec ℕ n → P → Prop} {R : Product P n} {a b : I} {x : Vec ℕ n}

theorem tuple_inj {x y : Vec ℕ n} (h : tuplePos a x = tuplePos b y) : a = b ∧ x = y :=
  ⟨(ix_inj h).1,nums_inj (ix_inj h).2⟩

theorem pack_mem (d : Persistent D) (h : D a x p) (l : Labels a x) :
    (member (pack D) a x).atCond p := by
  refine ⟨l,(some_at ..).mpr ?_⟩
  exact fun r k => ⟨r,le_rfl,a,(some_at ..).mpr fun s g =>
    ⟨s,le_rfl,x,rfl,fun t u => ⟨t,le_rfl,d (u.trans (g.trans k)) h⟩⟩⟩

theorem unpack (h : (member (pack D) a x).atCond p) : ∃ q ≤ p, D a x q := by
  obtain ⟨r,k,b,hit⟩ := (some_at ..).mp h.2 p le_rfl
  obtain ⟨s,l,y,u,e⟩ := (some_at ..).mp hit r le_rfl
  obtain ⟨rfl,rfl⟩ := tuple_inj u
  obtain ⟨q,m,z⟩ := e s le_rfl
  exact ⟨q,m.trans (l.trans k),z⟩

theorem pack_high (d : Persistent D) (leg : ∀ a x r, D a x r → Labels a x)
    (h : High D p) : (high n (pack D)).atCond p := by
  apply (all_at ..).mpr
  intro i
  apply (some_at ..).mpr
  intro q k
  obtain ⟨r,l,a,t,x,u⟩ := h q k i
  exact ⟨r,l,a,(some_at ..).mpr fun s m => ⟨s,le_rfl,x,t,
    Value.down _ m (pack_mem d u (leg _ _ _ u))⟩⟩

def Meets (R : Product P n) (p : P) (pol : Bool) : Prop :=
  ∀ q ≤ p, ∀ D : I → Vec ℕ n → P → Prop, Persistent D →
    (∀ a x r, D a x r → Labels a x) → High D q →
      ∃ r ≤ q, ∃ a b, a < b ∧ ∃ x y, D a x r ∧ D b y r ∧
        (if pol then R a x b y else (R a x b y)ᶜ).atCond r

theorem meet_of_sus (h : (Sus R).atCond p) (pol : Bool) : Meets R p pol := by
  intro q k D d leg u
  have hit := (imp_at ..).mp ((all_at ..).mp h (pack D)) q k (pack_high d leg u)
  have m : (pair R (pack D) pol).atCond q := by cases pol; exact hit.2; exact hit.1
  obtain ⟨r,l,a,j⟩ := (some_at ..).mp m q le_rfl
  obtain ⟨s,g,x,i⟩ := (some_at ..).mp j r le_rfl
  obtain ⟨t,o,b,w⟩ := (some_at ..).mp i s le_rfl
  obtain ⟨v,c,y,⟨ab,dx,dy⟩,e⟩ := (some_at ..).mp w t le_rfl
  obtain ⟨z,f,tx⟩ := unpack dx
  obtain ⟨r',f',ty⟩ := unpack (Value.down _ f dy)
  exact ⟨r',(f'.trans f).trans (c.trans (o.trans (g.trans l))),a,b,ab,x,y,
    d f' tx,ty,Value.down _ (f'.trans f) e⟩

theorem of_meet (h : ∀ pol, Meets R p pol) : (Sus R).atCond p := by
  apply (all_at ..).mpr
  intro Y
  apply (imp_at ..).mpr
  intro q k u
  let D (a : I) (x : Vec ℕ n) := (member Y a x).atCond
  have many : High D q := by
    intro r l i
    obtain ⟨s,m,a,t⟩ := (some_at ..).mp ((all_at ..).mp u i) r l
    obtain ⟨v,z,x,e,w⟩ := (some_at ..).mp t s le_rfl
    exact ⟨v,z.trans m,a,e,x,w⟩
  have get (pol : Bool) : (pair R Y pol).atCond q := by
    apply Value.regular
    intro s g
    obtain ⟨r,l,a,b,ab,x,y,t,v,e⟩ := h pol s (g.trans k) D
      (fun _ _ _ _ i => Value.down _ i) (fun _ _ _ w => w.1) (many.down g)
    refine ⟨r,l,(some_at ..).mpr ?_⟩
    intro r₁ l₁
    refine ⟨r₁,le_rfl,a,(some_at ..).mpr ?_⟩
    intro r₂ l₂
    refine ⟨r₂,le_rfl,x,(some_at ..).mpr ?_⟩
    intro r₃ l₃
    refine ⟨r₃,le_rfl,b,(some_at ..).mpr ?_⟩
    intro r₄ l₄
    have L := l₄.trans (l₃.trans (l₂.trans l₁))
    exact ⟨r₄,le_rfl,y,⟨ab,Value.down _ L t,Value.down _ L v⟩,Value.down _ L e⟩
  exact ⟨get true,get false⟩

end OmegaAD.Tree
