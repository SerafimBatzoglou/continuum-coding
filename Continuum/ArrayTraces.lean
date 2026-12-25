import Continuum.ArrayFusion

/-! # Support traces and size of the first forcing for writing the key -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
open BooleanTest.Game (left_at right_at pick_at)
variable {θ τ ρ : Cardinal.{0}} {P V I X Y : Type} [Preorder P]
  {p q r : P} {s : X → Set V} {idx : X → Index ρ} {W : X → P → Prop} {root : Set V}
variable {R : Type} [Preorder R] {π : Projection R P} {a : R}
open Grove (Node Levels SingleCC Agree branchAt moveTree agree_iff)
variable {B : Levels P θ ρ}

namespace Arrays
open OrderDual
variable {u v w : Order P V}

variable {m : ℕ}

theorem mu_le : #Mu ≤ width 1 := by
  rw [show #Mu = ℵ₁ from mk_ord_toType _,← succ_aleph0]
  exact height_le 1

theorem traces : Nonempty (Traces (ranked P V).toProjection (height 1) (width 1) V) := by
  have key (D : Set V) (h : #D < height 1) : #(D → Mu) ≤ width 1 := by
    rw [mk_arrow,lift_id,lift_id]
    exact (power_le_power_right mu_le).trans
      ((power_le_power_left (aleph0_pos.trans_le (infinite 1)).ne' (Order.lt_succ_iff.mp h)).trans_eq
        (power_width (Nat.lt_succ_self 0)))
  let e (D) (h) := ((le_def _ _).mp ((key D h).trans_eq (mk_ord_toType _).symm)).some
  refine ⟨univ,fun x => ⟨x,le_rfl,mem_univ _⟩,fun x => x.2.dom,
    fun x => (mk_le_aleph0_iff.mpr x.2.small.to_subtype).trans_lt (height_reg 0).unct,
    fun D h y => e D h (fun v => y.val.2.val v.val),?_⟩
  intro D sz x y sub eq p l k
  have f := (e D sz).injective eq
  obtain ⟨b,d,g⟩ := A.compatible (p := x.val.2) (q := y.val.2) (fun v m n =>
    congrFun f ⟨v,sub ⟨m,n⟩⟩)
  exact ⟨((p,min x.val.1.2 y.val.1.2),b),⟨⟨l,min_le_left _ _⟩,d⟩,
    ⟨⟨k,min_le_right _ _⟩,g⟩,le_rfl⟩

theorem size (sz : #V ≤ width (m+2)) : #(A V) ≤ width (m+2) := by
  let graph (p : A V) : {s : Set (V × Mu) // #s ≤ width 0} :=
    ⟨(fun x => (x,p.val x)) '' p.dom,mk_image_le.trans (mk_le_aleph0_iff.mpr p.small.to_subtype)⟩
  have inj : Function.Injective graph := by
    intro p q eq
    have h (x) (v : Mu) : (x ∈ p.dom ∧ p.val x = v) ↔ (x ∈ q.dom ∧ q.val x = v) := by
      have he := Set.ext_iff.mp (congrArg Subtype.val eq) (x,v)
      simpa [graph] using he
    apply le_antisymm
    · exact ⟨fun x hx => ((h x _).mpr ⟨hx,rfl⟩).1, fun x hx => ((h x _).mpr ⟨hx,rfl⟩).2⟩
    · exact ⟨fun x hx => ((h x _).mp ⟨hx,rfl⟩).1, fun x hx => ((h x _).mp ⟨hx,rfl⟩).2⟩
  exact (mk_le_of_injective inj).trans (bounded (infinite _) (power_width (by omega))
    (Iteration.ListName.prod (infinite _) sz (mu_le.trans (increasing.monotone (by omega)))))

theorem density (sizeV : #V ≤ width (m+2)) (den : DenseSize (width (m+2)) P) :
    DenseSize (width (m+2)) (Order P V) := by
  obtain ⟨D,sz,hit⟩ := den
  let rep (x : (D × (Index (height 1))ᵒᵈ) × A V) : Order P V := ((x.1.1.val,x.1.2),x.2)
  have c : #((Index (height 1))ᵒᵈ) ≤ width (m+2) :=
    (mk_ord_toType _).le.trans ((height_le 1).trans (increasing.monotone (by omega)))
  refine ⟨range rep,mk_range_le.trans (Iteration.ListName.prod (infinite _)
    (Iteration.ListName.prod (infinite _) sz c) (size sizeV)),?_⟩
  rintro ⟨⟨p,i⟩,a⟩
  obtain ⟨q,h,d⟩ := hit p
  exact ⟨_,mem_range_self ((⟨q,h⟩,i),a),⟨⟨d,le_rfl⟩,le_rfl⟩⟩

end Arrays

end Continuum.Preparation.Batch
end
