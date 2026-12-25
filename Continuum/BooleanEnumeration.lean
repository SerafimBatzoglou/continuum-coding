module

public import Continuum.BooleanCodes
public import Continuum.NiceNames

/-! # Converting arbitrary Boolean codes to decisions in the uniform bound theorem -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest
open SmallName Value Set Test

variable {P : Type} [Preorder P] {V : Type}

variable {p : P}

def bits (r : ℕ → Value P) : Bits P where
  bit m := (r m).atCond
  stable m _ _ le := (r m).down le

def pack (x : Real P) := bits fun n => x (Cantor.unpair n).1 (Cantor.unpair n).2

theorem pack_regular (x : Real P) : (pack x).Regular :=
  fun _ _ => Value.regular _

theorem packed (x y z : Real P) :
    bits (columns x y z) = Bits.common (pack x) (pack y) (pack z) := by
  apply Bits.ext
  funext m p
  apply propext
  change (columns x y z m).atCond p ↔ _
  simp only [columns,all_at,some_at,dense,Subtype.exists,inf_at,Bits.common,pack,
    bits,Cantor.unpair_pair,exists_prop]

theorem enumerates {r : ℕ → Value P} {i : Mu} (g : CodesAt r i p) :
    Nonempty (Bits.Enumeration (bits r) (Projection.id _) p i) := by
  obtain ⟨f,t,eq,dom,rel⟩ := g
  refine ⟨⟨fun x n => (f x n).atCond,fun _ _ _ _ l => Value.down _ l,
    fun u up x => (some_at ..).mp (t x) u up,?_,?_,?_⟩⟩
  · intro u up x a v
    exact (dom a u up).mpr ((some_at ..).mpr
      fun q qu => ⟨q,le_rfl,x,(f x a).down qu v⟩)
  · intro u up a v
    exact (some_at ..).mp ((dom a u up).mp v) u le_rfl
  · intro u up x y a b vx vy
    change (r (2 * Cantor.pair a b + 1)).atCond u ↔ x < y
    rw [rel a b u up,some_at]
    constructor
    · intro h
      obtain ⟨q,qu,z,hz⟩ := h u le_rfl
      obtain ⟨w,wq,l,hx,hy,lt⟩ := (some_at ..).mp hz q le_rfl
      have wu := wq.trans qu
      rw [(eq x z a a w (wu.trans up) ((f x a).down wu vx) hx).mpr rfl,
        (eq y l b b w (wu.trans up) ((f y b).down wu vy) hy).mpr rfl]
      exact lt
    · exact fun lt q qu => ⟨q,le_rfl,x,(some_at ..).mpr fun w wq =>
        ⟨w,le_rfl,y,(f x a).down (wq.trans qu) vx,(f y b).down (wq.trans qu) vy,lt⟩⟩

theorem bound_forces_low {I : Type} {β : Mu} {x : I → Real P} {a b c : I}
    (h : Exclusion.LowAt (pack ∘ x) β a b c) (p : P) :
    (low (columns (x a) (x b) (x c)) β).atCond p := by
  intro q _ g
  obtain ⟨u,_,i,le,code⟩ := g q le_rfl
  have e := enumerates code
  rw [packed] at e
  exact le.not_gt (h u i e.some)

end Continuum.BooleanTest
end
