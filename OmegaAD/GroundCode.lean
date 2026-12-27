import OmegaAD.Definition

/-! The actual old set C₀. Ground checks are evaluations on the same bits
for every extension. Arity is part of a color key. -/
noncomputable section
namespace OmegaAD.Tree
open Continuum Value Pattern Forcing Logic
variable {P : Type} [Preorder P] {n : ℕ}

abbrev Paint := ∀ n : ℕ, Vec I n → I → Vec ℕ n → ℕ

def bits (e : Table) (T : I → Ground) (f : Paint) : Bits :=
  {z | (∃ a b c d, z = index4 a b c d ∧ Q (source e) a b c d) ∨
       (∃ a n i, z = indexU a n i ∧ orders.f a n = i) ∨
       (∃ i a x b y, z = index i a x b y ∧ (T i).below a x b y) ∨
       (∃ n v a x, z = colorPos v a x (f n v a x))}

theorem disc {i j : ℕ} {a b : I} (h : ix (nat i) a = ix (nat j) b) : i = j :=
  nat.injective (ix_inj h).1

variable (e : Table) (T : I → Ground) (f : Paint)

theorem bit4 (a b c d : I) :
    index4 a b c d ∈ bits e T f ↔ Q (source e) a b c d := by
  constructor
  · rintro (⟨x,y,z,t,h,u⟩|⟨_,_,_,h,_⟩|⟨_,_,_,_,_,h,_⟩|⟨_,_,_,_,h⟩)
    · obtain ⟨rfl,l⟩ := ix_inj (ix_inj h).2
      obtain ⟨rfl,k⟩ := ix_inj l
      obtain ⟨rfl,rfl⟩ := ix_inj k
      exact u
    all_goals have w := disc h; contradiction
  · exact fun h => Or.inl ⟨_,_,_,_,rfl,h⟩

theorem bit6 (a : I) (n : ℕ) (i : I) :
    indexU a n i ∈ bits e T f ↔ orders.f a n = i := by
  constructor
  · rintro (⟨_,_,_,_,h,_⟩|⟨b,m,j,h,u⟩|⟨_,_,_,_,_,h,_⟩|⟨_,_,_,_,h⟩)
    · have w := disc h; contradiction
    · obtain ⟨rfl,l⟩ := ix_inj (ix_inj h).2
      obtain ⟨g,rfl⟩ := ix_inj l
      obtain rfl := nat.injective g
      exact u
    all_goals have w := disc h; contradiction
  · exact fun h => Or.inr (Or.inl ⟨_,_,_,rfl,h⟩)

theorem bit7 (i a : I) (x : ℕ) (b : I) (y : ℕ) :
    index i a x b y ∈ bits e T f ↔ (T i).below a x b y := by
  constructor
  · rintro (⟨_,_,_,_,h,_⟩|⟨_,_,_,h,_⟩|⟨j,c,u,d,v,h,k⟩|⟨_,_,_,_,h⟩)
    · have w := disc h; contradiction
    · have w := disc h; contradiction
    · obtain ⟨rfl,l⟩ := ix_inj (ix_inj h).2
      obtain ⟨rfl,m⟩ := ix_inj l
      obtain ⟨g,t⟩ := ix_inj m
      obtain ⟨rfl,j⟩ := ix_inj t
      obtain rfl := nat.injective g
      obtain rfl := nat.injective j
      exact k
    · have w := disc h; contradiction
  · exact fun h => Or.inr (Or.inr (Or.inl ⟨_,_,_,_,_,rfl,h⟩))

theorem bit8 (v : Vec I n) (a : I) (x : Vec ℕ n) (k : ℕ) :
    colorPos v a x k ∈ bits e T f ↔ k = f n v a x := by
  constructor
  · rintro (⟨_,_,_,_,h,_⟩|⟨_,_,_,h,_⟩|⟨_,_,_,_,_,h,_⟩|⟨m,w,b,y,h⟩)
    · have u := disc h; contradiction
    · have u := disc h; contradiction
    · have u := disc h; contradiction
    · obtain rfl := disc (ix_inj h).2
      obtain ⟨l,t⟩ := ix_inj (ix_inj (ix_inj h).2).2
      obtain rfl := encode_inj l
      obtain ⟨p,q⟩ := ix_inj t
      obtain ⟨rfl,j⟩ := ix_inj p
      obtain rfl := nums_inj j
      exact nat.injective q
  · rintro rfl
    exact Or.inr (Or.inr (Or.inr ⟨_,_,_,_,rfl⟩))

theorem read_bits :
    read (Forcing.check P (bits e T f)) = fun i => (T i).name P := by
  funext i a x b y
  exact Value.ext fun _ => bit7 e T f i a x b y

theorem color_bits (v : Vec I n) :
    color (Forcing.check P (bits e T f)) v =
      fun a x k => const P (k = f n v a x) := by
  funext a x k
  exact Value.ext fun _ => bit8 e T f v a x k

end OmegaAD.Tree
