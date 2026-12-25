module

public import Continuum.UniverseSet

/-! # Ambient injection checks and the definition of H by its predecessor -/

@[expose] public section
namespace Continuum.FiniteHeight.Unified
open Language Language.Checks Cardinal

theorem duo_iff (p x y : ZFSet.{0}) : Duo belongs p x y ↔ p = {x,y} := by
  constructor
  · rintro ⟨a,b,g⟩
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_insert_iff,ZFSet.mem_singleton]
    exact ⟨g _,by rintro (rfl|rfl) <;> assumption⟩
  · rintro rfl
    exact ⟨by simp [belongs],by simp [belongs],fun _ h => by simpa [belongs] using h⟩

theorem pair_iff (p x y : ZFSet.{0}) : Pair belongs p x y ↔ p = ZFSet.pair x y := by
  have eq : ({x,x} : ZFSet) = {x} := ZFSet.ext fun _ => by simp
  simp only [Pair,duo_iff,eq,exists_eq_right]
  exact duo_iff p _ _

theorem inject_iff (a b : ZFSet.{0}) :
    (∃ f, Inj belongs a b f) ↔ a.card ≤ b.card := by
  constructor
  · exact fun ⟨_,h⟩ => Existential.size_of_inj h
  · intro h
    obtain ⟨e⟩ : Nonempty (Height.Idx a ↪ Height.Idx b) := (le_def _ _).mp h
    let x (i) := (Height.enum a i).val
    let y (i) := (Height.enum b (e i)).val
    let f := ZFSet.range fun i => ZFSet.pair (x i) (y i)
    have link (v w) : Link belongs f v w ↔ ∃ i, x i = v ∧ y i = w := by
      simp only [Link,pair_iff,exists_eq_right,belongs,f,ZFSet.mem_range,ZFSet.pair_inj]
    refine ⟨f,?_,?_⟩
    · intro v hv
      obtain ⟨i,hi⟩ := (Height.enum a).surjective ⟨v,hv⟩
      exact ⟨_,(Height.enum b (e i)).property,(link _ _).mpr
        ⟨i,congrArg Subtype.val hi,rfl⟩⟩
    · intro w _ u _ v _ a b
      obtain ⟨i,rfl,h⟩ := (link _ _).mp a
      obtain ⟨j,rfl,g⟩ := (link _ _).mp b
      exact congrArg x (e.injective ((Height.enum _).injective (Subtype.ext (h.trans g.symm))))

def MemberH (k x : ZFSet.{0}) :=
  ∃ z f, Trans belongs z ∧ x ∈ z ∧ Inj belongs z k f

theorem memberH_iff (m : ℕ) (x : ZFSet.{0}) :
    MemberH (r m) x ↔ x ∈ universeSet m := by
  rw [universeSet_mem,← succ]
  have c : (r m).card = base m := by rw [r,Ordinal.card_toZFSet,card_ord]
  constructor
  · rintro ⟨z,f,t,h,i⟩
    exact ⟨z,t,Order.lt_succ_iff.mpr ((Existential.size_of_inj i).trans_eq c),h⟩
  · rintro ⟨z,t,h,hx⟩
    obtain ⟨f,g⟩ := (inject_iff z (r m)).mpr ((Order.lt_succ_iff.mp h).trans_eq c.symm)
    exact ⟨z,f,t,hx,g⟩

theorem identify (m : ℕ) {H : ZFSet.{0}} (exactH : ∀ x, x ∈ H ↔ MemberH (r m) x) :
    H = universeSet m := ZFSet.ext fun x => (exactH x).trans (memberH_iff m x)

end Continuum.FiniteHeight.Unified
