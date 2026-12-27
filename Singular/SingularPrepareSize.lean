import SingularPrepareCollapse
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Prepare
open Continuum Cardinal Set Value Preparation Batch
open SingularProduct (Through RegularIn)
open SingularProduct.Moving.Bound (Possible Hit)
local notation "Ix" => Continuum.Index
variable {P I J Y : Type} [Preorder P] {p q : P}
    {ν Δ μ : Cardinal.{0}} {α β : Ordinal.{0}}


open SingularProduct.Moving.Bound
variable {f : I → Y → Value (Cond P ν Δ)} {u v : Term P ν Δ}

def encode (u : Term P ν Δ) : P × Ix ν → Option (Ix Δ) := by
  classical
  exact fun t => if h : ∃ y, u.graph t.1 t.2 y then some (Classical.choose h) else none

theorem encodeEq (t : P) (i : Ix ν) (y : Ix Δ) :
    encode u (t,i) = some y ↔ u.graph t i y := by
  unfold encode
  split
  · rename_i h
    have a := Classical.choose_spec h
    exact ⟨fun e => Option.some.inj e ▸ a,fun m => congrArg some (u.single a m)⟩
  rename_i h
  exact ⟨(fun e => by cases e),fun m => (h ⟨y,m⟩).elim⟩

theorem encodeInj : Function.Injective (encode (P := P) (ν := ν) (Δ := Δ)) := by
  rintro ⟨g,d,a,b⟩ ⟨h,e,k,j⟩ l
  have t (q : P) (i : Ix ν) (y : Ix Δ) : g q i y ↔ h q i y := by
    exact (encodeEq (u := ⟨g,d,a,b⟩) q i y).symm.trans
      (by rw [l]; exact encodeEq q i y)
  have eq : g = h := funext fun q => funext fun i => funext fun y => propext (t q i y)
  subst h
  rfl

theorem size (inf : ℵ₀ ≤ ν) (l : ν ≤ μ) (m : #P ≤ μ)
    (gch : 2 ^ μ = Δ) : #(Cond P ν Δ) ≤ Δ := by
  let f (x : Cond P ν Δ) := (x.base,encode x.term)
  have i : Function.Injective f := by
    rintro ⟨p,u⟩ ⟨q,v⟩ e
    obtain rfl := show p = q from congrArg Prod.fst e
    obtain rfl := encodeInj (show encode u = encode v from congrArg Prod.snd e)
    rfl
  have big : ℵ₀ ≤ μ := inf.trans l
  have md : μ < Δ := (cantor _).trans_eq gch
  have b := big.trans md.le
  apply (mk_le_of_injective i).trans
  simp only [mk_prod,mk_arrow,Cardinal.lift_id,mk_option,mk_ord_toType]
  rw [add_eq_left b (one_le_aleph0.trans b)]
  apply (mul_le_mul' (m.trans md.le)
    (power_le_power_left (aleph0_pos.trans_le b).ne' ((mul_le_mul' m l).trans_eq (mul_eq_self big)))).trans
  rw [← gch,← power_mul,mul_eq_self big,gch,mul_eq_self b]

end Singular.Wide.Prepare
end
