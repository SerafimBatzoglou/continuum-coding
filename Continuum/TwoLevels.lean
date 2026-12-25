module

public import Continuum.LevelMaps
public import Continuum.MappedRows

/-! # Reading the reals and deciding the colors at independent heights -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest
open SmallName Value Set Test

variable {P : Type} [Preorder P] {V : Type}

open Cardinal Exclusion Tags
variable {X Y : Type} {tag : V → Mu} {z : V → Mu → Mu} {j : Mu}

theorem low_rows (e : Levels (Level (Labels.label tag z) X Y) P) (ccc : CCC P)
    (groups : Supplies j tag z) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (inj : Function.Injective z) (x : Kappa → Real P) :
    ∃ (J : Type) (f : J ↪ Kappa) (β : Mu), ℵ₁ < #J ∧ Labels.zero < β ∧
      Rows j (fun a b w => ∀ p, (edges x β (f a) (f b) (f w)).atCond p) := by
  obtain ⟨I,g,γ,big,y,read⟩ := e.sequence ccc x
  have size : #Kappa ≤ #I := by
    rw [show #Kappa = ℵ_ 2 from mk_ord_toType _,
      show (ℵ_ 2 : Cardinal.{0}) = Order.succ ℵ₁ by rw [succ_aleph,one_add_one_eq_two],Order.succ_le_iff]
    exact big
  obtain ⟨a⟩ := (Cardinal.le_def _ _).mp size
  obtain ⟨J,f,β,large,pos,rows⟩ := thinned_rows groups ch inj (y ∘ a)
  let k := f.trans a
  refine ⟨J,k.trans g,β,large,pos,?_⟩
  intro D b sz
  obtain ⟨Y,cross⟩ := rows D b sz
  refine ⟨Y,?_⟩
  intro u v w edge l m n p
  simp only [edges,Function.Embedding.trans_apply,← read]
  exact Map.low_edge (e.read γ) (x := y ∘ k) (cross u v w edge l m n) p

theorem two_levels (e : Levels (Level (Labels.label tag z) X Y) P) (ccc : CCC P)
    (groups : Supplies j tag z) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (inj : Function.Injective z) (x : Kappa → Real P) : Blocked j x := by
  obtain ⟨J,f,β,large,pos,rows⟩ := low_rows e ccc groups ch inj x
  refine ⟨β,pos,?_⟩
  intro c p full
  choose u up v dec using fun a => (some_at ..).mp (full (f a)) p le_rfl
  choose t read using fun a => e.condition (u a)
  obtain ⟨D,b,η,big,same⟩ := Levels.thin large t
  choose q hq using fun i => read (b i) η (same i).le
  let g := b.trans f
  let L : Triples D := fun a d w => ∀ r, (edges x β (g a) (g d) (g w)).atCond r
  have newRows : Rows j L := fun I a sz => rows I (a.trans b) sz
  let d := fun a => (v (b a),η)
  obtain ⟨s⟩ := schedule big (level_thins ch) newRows d q
  let a := s.Y (Hub.c,0)
  obtain ⟨r,hr⟩ := e.realize η (q a)
  have h := hq a _ hr
  obtain ⟨w,wr,wu⟩ := h r le_rfl
  refine ⟨w,wu.trans (up _),CopyAt.embed g ?_⟩
  have hw : (e.read η (cone s.base)).atCond w := by
    have le : cone (q a) ≤ cone s.base := le_cone.mpr
      (fun t tq => ⟨t,le_rfl,tq.trans (s.below _ _)⟩)
    exact Value.down _ wr (OrderHomClass.mono (e.read η) le r hr)
  exact mapped_rows _ s hw
    (fun i => (hq i).trans (le_cone.mpr (dec (b i)))) (fun _ _ _ h => h)

end Continuum.BooleanTest
end
