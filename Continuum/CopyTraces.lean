import Continuum.PresentationBits

/-! # Recovering ground copies from arbitrary Boolean names -/

noncomputable section
namespace Continuum.BooleanTest.Universal
open Value Language Source Presentation Presented

variable {P X : Type} [Preorder P] {p q r : P} {t : ℕ → Value P}
    {D : Triples X} {f : ℕ → X → Value P} {u : Seq}

theorem pick {ι : Type} {g : ι → Value P} (i : ι) (h : (g i).atCond p) :
    (⨆ j, g j).atCond p :=
  (some_at ..).mpr fun q l => ⟨q,le_rfl,i,Value.down _ l h⟩

def active (t : ℕ → Value P) (i : ℕ) :=
  evaluate t {depth i} (fun a => Block.Active (serial a) i)

def edge (t : ℕ → Value P) (i j k : ℕ) :=
  evaluate t {depth i,depth j,depth k}
    (fun a => Block.Edge (serial a) (pattern a) i j k)

/-- The source real is arbitrary. In particular it is not assumed
to present an ordinal, or to be decided by any single condition. -/
structure Embeds (p : P) (t : ℕ → Value P) (D : Triples X) (f : ℕ → X → Value P) : Prop where
  total : ∀ i q, q ≤ p → (active t i).atCond q → (⨆ x, f i x).atCond q
  inj : ∀ i j x y q, q ≤ p → (f i x).atCond q → (f j y).atCond q → (i = j ↔ x = y)
  maps : ∀ i j k x y z q, q ≤ p → (edge t i j k).atCond q →
    (f i x).atCond q → (f j y).atCond q → (f k z).atCond q → D x y z

/-- A sequence of simultaneous finite approximations. No lower bound
for the sequence is required. -/
structure Trace (q : P) (t : ℕ → Value P) (f : ℕ → X → Value P) where
  real : Seq
  images : ℕ → X
  stage : ℕ → P
  below : ∀ n, stage n ≤ q
  bits : ∀ n i, i ≤ n → (lit (t i) (real i)).atCond (stage n)
  point : ∀ n i, i ≤ n → Block.Active (serial real) i → (f i (images i)).atCond (stage n)

theorem bit (v : Value P) (p : P) : ∃ q ≤ p, ∃ b, (lit v b).atCond q := by
  obtain ⟨q,l,h|h⟩ := Value.casesAt v p
  · exact ⟨q,l,true,h⟩
  · exact ⟨q,l,false,h⟩

theorem Embeds.trace_with (h : Embeds p t D f) (x₀ : X) (l : q ≤ p)
    (R : ℕ → P → Prop) (dense : ∀ i z, z ≤ q → ∃ v ≤ z, R i v)
    (mono : ∀ i v z, z ≤ v → R i v → R i z) :
    ∃ w : Trace q t f, Antitone w.stage ∧ ∀ i, R i (w.stage i) := by
  let C := {z : P // z ≤ q}
  have step (i : ℕ) (s : C) :
      ∃ r : C, r.val ≤ s.val ∧ ∃ b x, (lit (t i) b).atCond r.val ∧
        ∀ z ≤ r.val, ∀ a : Seq, (lit (t (depth i)) (a (depth i))).atCond z →
          Block.Active (serial a) i → (f i x).atCond z := by
    obtain ⟨v,k,b,m⟩ := bit (t i) s.val
    obtain ⟨w,d,c,e⟩ := bit (t (depth i)) v
    have wq := d.trans (k.trans s.property)
    by_cases ok : ∃ a : Seq, a (depth i) = c ∧ Block.Active (serial a) i
    · obtain ⟨a,rfl,y⟩ := ok
      have u : (active t i).atCond w := by
        apply pick (⟨a,y⟩ : {a // Block.Active (serial a) i})
        apply (all_at ..).mpr
        rintro ⟨j,hj⟩
        obtain rfl := Finset.mem_singleton.mp hj
        exact e
      obtain ⟨r,o,x,g⟩ := (some_at ..).mp (h.total i w (wq.trans l) u) w le_rfl
      exact ⟨⟨r,o.trans wq⟩,o.trans (d.trans k),b,x,Value.down _ (o.trans d) m,
        fun _ a _ _ _ => Value.down _ a g⟩
    · exact ⟨⟨w,wq⟩,d.trans k,b,x₀,Value.down _ d m,fun _ u a g y =>
        (ok ⟨a,lit_unique g (Value.down _ u e),y⟩).elim⟩
  have both (i : ℕ) (s : C) :
      ∃ r : C, r.val ≤ s.val ∧ R i r.val ∧ ∃ b x, (lit (t i) b).atCond r.val ∧
        ∀ z ≤ r.val, ∀ a : Seq, (lit (t (depth i)) (a (depth i))).atCond z →
          Block.Active (serial a) i → (f i x).atCond z := by
    obtain ⟨v,d,b,x,m,e⟩ := step i s
    obtain ⟨z,k,y⟩ := dense i _ v.property
    exact ⟨⟨z,k.trans v.property⟩,k.trans d,y,b,x,Value.down _ k m,
      fun _ u => e _ (u.trans k)⟩
  choose next lower hits b x v e using both
  let s := Nat.rec (motive := fun _ => C) (⟨q,le_rfl⟩ : C) next
  have dec : Antitone (fun i => (s i).val) := antitone_nat_of_succ_le fun i => lower i (s i)
  let a := fun i => b i (s i)
  have bits (n i : ℕ) (u : i ≤ n) : (lit (t i) (a i)).atCond (s (n+1)).val :=
    Value.down _ (dec (Nat.succ_le_succ u)) (v i (s i))
  let N := fun n : ℕ => max n ((Finset.range (n+1)).sup depth)
  have nm : Monotone N := by
    intro i j hij
    exact max_le_max hij (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hij)))
  refine ⟨⟨a,fun i => x i (s i),fun n => (s (N n+1)).val,fun n => (s (N n+1)).property,
    fun n i u => bits _ _ (u.trans (le_max_left _ _)),?_⟩,
    fun _ _ e => dec (Nat.succ_le_succ (nm e)),
    fun i => mono i _ _ (dec (Nat.succ_le_succ (show i ≤ N i from le_max_left _ _))) (hits i (s i))⟩
  intro n i u y
  have v : depth i ≤ N n := le_max_of_le_right (Finset.le_sup (f := depth)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le u)))
  exact e i (s i) _ (dec (Nat.succ_le_succ (u.trans (le_max_left _ _)))) a (bits _ _ v) y

theorem Embeds.trace (h : Embeds p t D f) (x₀ : X) (l : q ≤ p) : Nonempty (Trace q t f) := by
  obtain ⟨w,_⟩ := h.trace_with x₀ l (fun _ _ => True)
    (fun _ z _ => ⟨z,le_rfl,trivial⟩) (fun _ _ _ _ _ => trivial)
  exact ⟨w⟩

end Continuum.BooleanTest.Universal
end
