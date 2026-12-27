import OmegaAD.Present
import OmegaAD.Enumeration

/-! Three tables encoded on the reserved tail. No family parameter is used by
the formal decoder. The table e is only used when proving the interpretation. -/
noncomputable section
namespace OmegaAD
open Pattern Continuum

theorem inc_strict : StrictMono inc := by
  intro a b h
  exact (inc_le.mpr h).trans_lt (inc_higher _)

theorem jump_strict (n : ℕ) : StrictMono (fun a => jump a n) := by
  induction n with
  | zero => exact strictMono_id
  | succ n ih => exact inc_strict.comp ih

def place (tag : ℕ) (a b : I) : I := jump (ix (nat tag) (ix a b)) 7

theorem place_late (tag : ℕ) (a b : I) : nat 6 < place tag a b := by
  have h := (jump_strict 7).monotone (zero_le (ix (nat tag) (ix a b)))
  change jump (nat 0) 7 ≤ place tag a b at h
  rw [jump_nat] at h
  exact (nat_lt.mpr (by decide : 6 < 7)).trans_le h

theorem place_inj {u v : ℕ} {a b c d : I} (h : place u a b = place v c d) :
    u = v ∧ a = c ∧ b = d :=
  let e := ix_inj ((jump_strict 7).injective h)
  ⟨nat.injective e.1,ix_inj e.2⟩

def field (e : Table) : ℕ → I → I → Prop
  | 0 => e.len
  | 1 => fun a b => b ∈ e.word a
  | 2 => fun a b => b ∈ e.guess a
  | _ => fun _ _ => False

def payload (e : Table) : Bits := {d | ∃ t a b, d = place t a b ∧ field e t a b}

theorem place_mem (e : Table) (t : ℕ) (a b : I) :
    place t a b ∈ payload e ↔ field e t a b := by
  constructor
  · rintro ⟨_,_,_,h,k⟩
    obtain ⟨rfl,rfl,rfl⟩ := place_inj h
    exact k
  · exact fun h => ⟨_,_,_,rfl,h⟩

def source (e : Table) := ground orders slot (payload e)

theorem source_field (e : Table) (t : ℕ) (a b : I) :
    Q (source e) (nat 3) (nat 5) (nat 6) (place t a b) ↔ field e t a b :=
  (data_ground _ _ _ (place_late t a b)).trans (place_mem e t a b)

def index4 (a b c d : I) := ix (nat 4) (ix a (ix b (ix c d)))

namespace Forcing
open StationaryName Value Cardinal
variable {P : Type} [Preorder P] {p q : P} {C A : Name P} {e : Table}

def fromRows (A : Name P) : Name P := fun i => Read coords A (ix i (nat 0))
def quad (C : Name P) (a b c d : I) : Value P := C (index4 a b c d)
def data (C : Name P) (t : ℕ) (a b : I) : Value P :=
  quad C (nat 3) (nat 5) (nat 6) (place t a b)

def Interprets (C : Name P) (e : Table) (p : P) : Prop :=
  ∀ q ≤ p, ∀ t a b, (data C t a b).atCond q ↔ field e t a b

def ReadsColumn (C : Name P) (T : P → Column) (p : P) : Prop :=
  ∀ q ≤ p, ∀ a b c d, Four a b c d → ((quad C a b c d).atCond q ↔ Q (T q) a b c d)

theorem reads_ground (h : ReadsColumn C (fun _ => source e) p) : Interprets C e p :=
  fun q l t a b => (h q l _ _ _ _ (data_four (place_late t a b))).trans
    (source_field _ _ _ _)

theorem from_build {z : Bits} (all : e.Covers z) {on : Bool} :
    fromRows (check P (coords.Build on e z)) = check P {i | ix i (nat 0) ∈ z} := by
  funext i
  apply Value.ext
  intro q
  exact (read_check _ _).trans (by rw [Layout.read_build all]; rfl)

theorem cert_eq (C b : Bits) (all : e.Covers (Tracks C b)) (on : Bool) :
    fromRows (check P (coords.Build on e (Tracks C b))) = check P C := by
  rw [from_build all]
  exact congrArg (check P) (Set.ext (track_left C b))

theorem read_unique (cp : ClosurePoints ℵ₁ P) (F : Frame P p) (src : F.base = source e)
    (h : ReadsColumn C F.target p) (codes : Coded p F.target slot) :
    Interprets C e p := by
  have R : Rigid F slot := {
    closure := cp
    source := by rw [src]; exact coded_ground _ _ _ slot_inj p
    target := codes
    localQ := by
      intro q l a b c d f dense
      apply (h q l a b c d f).mp
      apply Value.regular
      intro r k
      obtain ⟨u,m,g⟩ := dense r k
      exact ⟨u,m,(h u (m.trans (k.trans l)) a b c d f).mpr g⟩
    monoQ := fun l k a b c d f g => (h _ (k.trans l) a b c d f).mp
      (Value.down _ k ((h _ l a b c d f).mpr g)) }
  apply reads_ground
  intro q l a b c d f
  exact (h q l a b c d f).trans ((R.column l f).trans (by rw [src]))

end Forcing
end OmegaAD
