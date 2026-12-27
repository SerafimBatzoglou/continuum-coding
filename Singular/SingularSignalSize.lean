import SingularSignalKnaster
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal
open Continuum Cardinal Value Set
local notation "Ix" => Continuum.Index
variable {P R I : Type} [Preorder P] [Preorder R] {π : Projection R P}
    {r : R} {p : P} {ρ : Cardinal.{0}}

local notation "H₁" => Continuum.Index ℵ₁

open BooleanTest (lit)
variable {L : (Fin 4 → I) → ℕ → Value P}

namespace Board
variable {p q r : Board L} {x y : I} {a b : H₁}

def list (p : Board L) : Few (I × Track) :=
  ⟨(fun i => (i,p.walk i)) '' p.s,p.tiny.image _⟩

theorem recover (e : p.list = q.list) (x : I) (h : x ∈ p.s) :
    x ∈ q.s ∧ p.node x = q.node x := by
  have d : (x,p.walk x) ∈ q.list.val := e ▸
    (show (x,p.walk x) ∈ p.list.val from ⟨x,h,rfl⟩)
  obtain ⟨y,k,j⟩ := d
  obtain ⟨rfl,v⟩ := Prod.mk.inj j
  exact ⟨k,congrArg Subtype.val v.symm⟩

theorem size (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (inf : ℵ₁ ≤ ρ) (cap : ρ ^ ℵ₀ ≤ ρ) (idx : #I ≤ ρ) (sm : #P ≤ ρ) :
    #(Board L) ≤ ρ := by
  let f (p : Board L) := (p.base,p.code,p.list)
  have inj : Function.Injective f := by
    intro p q e
    obtain ⟨k,u⟩ := Prod.mk.inj e
    obtain ⟨g,h⟩ := Prod.mk.inj u
    have a : p.s = q.s := Set.Subset.antisymm (fun i l => (recover h i l).1)
      (fun i l => (recover h.symm i l).1)
    have b : p.d = q.d := congrArg Subtype.val (Prod.mk.inj g).1
    have c : p.bits = q.bits := congrArg Subtype.val (Prod.mk.inj (Prod.mk.inj g).2).1
    have d : p.node = q.node := by
      funext x
      by_cases hx : x ∈ p.s
      · exact (recover h x hx).2
      funext i
      exact (p.empty _ _ (.inl hx)).trans (q.empty _ _ (.inl (a ▸ hx))).symm
    cases p
    cases q
    congr
  have l := aleph0_lt_aleph_one.le.trans inf
  exact (mk_le_of_injective inj).trans (times l sm (times l ((patterns ch).trans inf)
    (few l cap (times l idx ((tracks ch).trans inf)))))

theorem over [Nonempty I] (L : Data I P) : (head L).ClosedOver ℵ₁ := by
  intro i g anti p l
  have : Countable (Iio i) := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp (Continuum.Index.small i))
  cases isEmpty_or_nonempty ↥(Iio i) with
  | inl _ => exact ⟨start p (Classical.arbitrary I),le_rfl,fun j => isEmptyElim j⟩
  | inr _ =>
    obtain ⟨q,c,k,_⟩ := combine g anti.directed_ge l
    exact ⟨q,c.le,k⟩

theorem onto [Nonempty I] (L : Data I P) : Function.Surjective (head L).proj :=
  fun p => ⟨start p (Classical.arbitrary I),rfl⟩

end Board
end Singular.Signal
end
