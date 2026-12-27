import Continuum.StationaryName
import Continuum.TableChain

/-! The decoder only uses bits read from the proposed subset. Distinct certificates
can have different representations. The table law is used only on valid codes. -/
noncomputable section
namespace OmegaAD
open Set Cardinal Continuum
abbrev I := Index ℵ₁
abbrev Bits := Set I

def Stationary (x : Bits) : Prop := ∀ c : Bits, IsClub c → ∃ i ∈ c, i ∈ x

theorem smallBound {X : Type} (s : #X < ℵ₁) (f : X → I) :
    ∃ t : I, ∀ x, f x < t := by
  by_contra! h
  have co : IsCofinal (range f) := fun i =>
    let ⟨x,hx⟩ := h i
    ⟨_,⟨x,rfl⟩,hx⟩
  exact s.not_ge (regular_mu.cof_eq.ge.trans ((Order.cof_le co).trans mk_range_le))

theorem longRange {f : I → I} (inj : Function.Injective f) (i : I) :
    ∃ a, i ≤ f a := by
  by_contra! h
  let g : I → Iio i := fun a => ⟨f a,h a⟩
  have hle := mk_le_of_injective (f := g) fun _ _ e => inj (congrArg Subtype.val e)
  exact (Index.small i).not_ge ((mk_ord_toType ℵ₁).ge.trans hle)

structure Layout where
  mark : (I × I × Bool) ↪ I
  zone : Bits
  apart : ∀ a i t, mark (a,i,t) ∉ zone

structure Table where
  len : I → I → Prop
  word : I → Bits
  guess : I → Bits

def Agrees (a : I) (x y : Bits) : Prop := ∀ j < a, j ∈ x ↔ j ∈ y

theorem Agrees.join {a : I} {w x y : Bits} (h : Agrees a w x) (k : Agrees a w y) :
    Agrees a x y := fun j l => (h j l).symm.trans (k j l)

def Table.Hit (e : Table) (z : Bits) (a i : I) : Prop :=
  e.len i a ∧ Agrees a (e.word i) z

def Table.Single (e : Table) : Prop :=
  ∀ z a i j, e.Hit z a i → e.Hit z a j → i = j

def Table.Covers (e : Table) (z : Bits) : Prop := ∀ a, ∃ i, e.Hit z a i

namespace Layout
variable (L : Layout)

def read (A : Bits) : Bits := {a | ∃ i, L.mark (a,i,true) ∈ A}

def row (A : Bits) (a : I) (u : I × Bool) : Prop := L.mark (a,u) ∈ A

def Extra (e : Table) (z : Bits) : Bits :=
  {d | d ∈ L.zone ∧ Agrees d (e.guess d) z}

def Build (withLimits : Bool) (e : Table) (z : Bits) : Bits :=
  {x | (∃ a i t, x = L.mark (a,i,t) ∧ e.Hit z a i ∧ (t = true ↔ a ∈ z)) ∨
    (withLimits = true ∧ x ∈ L.Extra e z)}

structure Test (withLimits : Bool) (e : Table) (A : Bits) : Prop where
  total : ∀ a, ∃! u, L.row A a u
  hit : ∀ a i t, L.mark (a,i,t) ∈ A → e.Hit (L.read A) a i
  off : ∀ x, x ∉ range L.mark →
    (x ∈ A ↔ withLimits = true ∧ x ∈ L.Extra e (L.read A))

variable {L} {on : Bool} {A B z w : Bits} {e : Table}

theorem at_mark (a i : I) (t : Bool) :
    L.mark (a,i,t) ∈ L.Build on e z ↔ e.Hit z a i ∧ (t = true ↔ a ∈ z) := by
  constructor
  · rintro (⟨b,j,s,h,hit,bit⟩ | ⟨_,zone,_⟩)
    · cases L.mark.injective h
      exact ⟨hit,bit⟩
    · exact (L.apart _ _ _ zone).elim
  · exact fun h => Or.inl ⟨a,i,t,rfl,h⟩

theorem read_build (all : e.Covers z) : L.read (L.Build on e z) = z := by
  ext a
  constructor
  · rintro ⟨i,hi⟩
    exact (at_mark _ _ _ |>.mp hi).2.mp rfl
  · intro h
    exact ⟨_,(at_mark a (all a).choose true).mpr
      ⟨(all a).choose_spec,iff_of_true rfl h⟩⟩

theorem bit_exists (p : Prop) : ∃ t : Bool, t = true ↔ p := by
  by_cases h : p
  · exact ⟨true,iff_of_true rfl h⟩
  · exact ⟨false,iff_of_false Bool.false_ne_true h⟩

theorem build_test (uniq : e.Single) (all : e.Covers z) : L.Test on e (L.Build on e z) := by
  constructor
  · intro a
    obtain ⟨i,hi⟩ := all a
    obtain ⟨t,ht⟩ := bit_exists (a ∈ z)
    refine ⟨(i,t),(at_mark a i t).mpr ⟨hi,ht⟩,?_⟩
    rintro ⟨j,s⟩ h
    obtain ⟨hj,hs⟩ := (at_mark a j s).mp h
    have eq := uniq z a j i hj hi
    have st : s = true ↔ t = true := hs.trans ht.symm
    have : s = t := by cases s <;> cases t <;> simp_all
    exact Prod.ext eq this
  · intro a i t hi
    rw [read_build all]
    exact ((at_mark _ _ _).mp hi).1
  · intro x hx
    rw [read_build all]
    exact ⟨fun h => Or.resolve_left h fun ⟨a,i,t,eq,_⟩ => hx ⟨(a,i,t),eq.symm⟩,Or.inr⟩

theorem Test.reconstruct (h : L.Test on e A) (uniq : e.Single) :
    A = L.Build on e (L.read A) := by
  ext x
  by_cases m : x ∈ range L.mark
  · obtain ⟨⟨a,i,t⟩,rfl⟩ := m
    rw [at_mark]
    constructor
    · intro hit
      refine ⟨h.hit _ _ _ hit,fun ht => ⟨i,ht ▸ hit⟩,?_⟩
      rintro ⟨j,hj⟩
      exact congrArg Prod.snd ((h.total a).unique (show L.row A a (i,t) from hit)
        (show L.row A a (j,true) from hj))
    · rintro ⟨hit,bit⟩
      obtain ⟨⟨j,s⟩,hjs,_⟩ := h.total a
      have eq := uniq _ _ _ _ hit (h.hit a j s hjs)
      subst j
      have st : s = true ↔ t = true := by
        rw [bit]
        constructor
        · rintro rfl
          exact ⟨i,hjs⟩
        · rintro ⟨k,hk⟩
          exact congrArg Prod.snd ((h.total a).unique hjs
            (show L.row A a (k,true) from hk))
      have he : s = t := by cases s <;> cases t <;> simp_all
      subst t
      exact hjs
  · rw [h.off _ m]
    exact ⟨Or.inr, fun v => Or.resolve_left v fun ⟨a,i,t,eq,_⟩ => m ⟨(a,i,t),eq.symm⟩⟩

end Layout
end OmegaAD
