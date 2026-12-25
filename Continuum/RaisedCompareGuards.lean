import Continuum.RaisedCompareSplit

/-! # The scope and both signs of the membership comparison -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Preparation
open Preparation.Batch (width infinite height_le)
open Template Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : ℕ}
    {D : Obj P → Value P} {G : NodeAt (m+1) → Obj P → Value P}
    {x y z : Obj P} {i j : NodeAt (m+1)}

open Language.Matrix (add)
open Iteration.Final
variable {F : Language.Matrix (Params m)}

variable {φ : Existential FiniteHeight.Entry} {bag b : Obj P}

open ListAt
variable {A : Obj P}
variable {H : Obj P → Value P}

def allowed (m : ℕ) (full : Bool) (x y : Obj P) :=
  if full then (⊤ : Value P) else powerDomain m x ⊓ powerDomain m y

theorem guard_value (m : ℕ) (full : Bool) (x y : Obj P) :
    truth (Catalog.guard full) (entry (topSet P m) x y) = allowed m full x y := by
  cases full
  · rw [Catalog.guard,ite_eq_right (by decide),Compiled.t_and,truth_sub,truth_sub]
    rfl
  · rw [Catalog.guard,ite_eq_left rfl,Compiled.t_eq]
    exact top_unique fun p _ => eq_refl _ _

theorem good_sign (m : ℕ) (full : Bool) (x y : Obj P) :
    comparison m (Catalog.positive full φ) H x y =
      allowed m full x y ⊓ comparison m (Catalog.splitTest φ) H x y := by
  unfold comparison existsIn
  rw [inf_iSup_eq]
  apply iSup_congr
  intro w
  have e : add (entry (topSet P m) x y) w ∘ some = entry (topSet P m) x y := rfl
  rw [Catalog.positive,Compiled.t_and,truth_rename,e,guard_value,inf_left_comm]

theorem bad_sign (m : ℕ) (full : Bool) (inc : ∀ x, Packed (width m) x → H x = ⊤) (x y : Obj P) :
    comparison m (Catalog.negative full φ) H x y = (allowed m full x y)ᶜ ⊔
      (x =ᴮ y ⊔ comparison m (Catalog.splitTest φ) H y x) := by
  have all : (⨆ w, H w) = ⊤ := top_unique (le_iSup_of_le (levels P m 0)
    (inc _ (levels_small _)).ge)
  have one (w : Obj P) :
      truth (Catalog.negative full φ).check (add (entry (topSet P m) x y) w) =
        ((allowed m full x y)ᶜ ⊔ x =ᴮ y) ⊔ checksRow m (Catalog.splitTest φ) y x w := by
    have e : add (entry (topSet P m) x y) w ∘ some = entry (topSet P m) x y := rfl
    have s : add (entry (topSet P m) x y) w ∘ Option.map Catalog.swap =
        add (entry (topSet P m) y x) w := by
      funext i
      rcases i with _|(_|_|_) <;> rfl
    rw [Catalog.negative,truth_or,truth_rename,e,truth_or,Compiled.t_neg,guard_value,
      Compiled.t_eq,Existential.rename,truth_rename,s]
    rfl
  unfold comparison existsIn
  simp only [one,inf_sup_left,iSup_sup_eq,← iSup_inf_eq,all,top_inf_eq,sup_assoc]
  rfl



/-- The guards only have to be exact on the square of H. -/
def InScope (p : P) (m : ℕ) (D : Obj P → Value P) (full : Bool) :=
  ∀ x y q, q ≤ p → (hereditary (Batch.height (m+1)) x).atCond q →
    (hereditary (Batch.height (m+1)) y).atCond q →
    ((allowed m full x y).atCond q ↔ (D x ⊓ D y).atCond q)

theorem full_cut (x : Obj P) (h : Packed (width m) x) :
    hereditary (Batch.height (m+1)) x = ⊤ := by
  apply top_unique
  apply le_iSup_of_le (width m)
  apply le_iSup_of_le (Order.lt_succ _)
  intro p _
  apply (SmallName.Internal.small_iff ..).mpr
  intro q _
  obtain ⟨Z,f,u,t,c,_⟩ := h.witness (infinite m) q
  exact ⟨q,le_rfl,Z,f,u,t,c⟩

theorem ListAt.signs (a : ListAt p D G) (c : Certified p G φ) (lev : Batch.AdjustedLevels P m)
    (cap : CollectsAt (width m) P) {full : Bool} (scope : InScope p m D full) (l : q ≤ p)
    (hx : (hereditary (Batch.height (m+1)) x).atCond q) (hy : (hereditary (Batch.height (m+1)) y).atCond q) :
    let H := hereditary (P := P) (Batch.height (m+1))
    ((comparison m (Catalog.positive full φ) H x y).atCond q ↔ (earlier G x y).atCond q) ∧
    ((comparison m (Catalog.negative full φ) H x y).atCond q ↔ (earlier G x y)ᶜ.atCond q) := by
  intro H
  have inc := full_cut (m := m) (P := P)
  rw [good_sign,bad_sign _ _ inc,inf_at,scope _ _ _ l hx hy,imp_at]
  constructor
  · exact ⟨fun h => (a.compare_split c lev cap inc l h.1.2).mp h.2,fun h =>
      ⟨a.typed l h,(a.compare_split c lev cap inc l (a.typed l h).2).mpr h⟩⟩
  constructor
  · intro h r d b
    have rp := d.trans l
    have t := a.typed rp b
    obtain ⟨s,k,e|e⟩ := h r d ((scope x y r rp (Value.down _ d hx)
      (Value.down _ d hy)).mpr t) r le_rfl
    · exact a.different rp b s k e
    have sp := k.trans rp
    have back := (a.compare_split c lev cap inc sp (Value.down _ k t.1)).mp e
    exact a.different sp (a.transitive sp (Value.down _ k b) back) s le_rfl (eq_refl _ _)
  · intro h r d u
    have rp := d.trans l
    have t := (scope x y r rp (Value.down _ d hx) (Value.down _ d hy)).mp u
    apply Value.regular
    intro s k
    obtain ⟨w,b,f|f⟩ := a.total rp t.1 t.2 s k
    · exact (h w (b.trans (k.trans d)) f).elim
    obtain ⟨z,e,v|v⟩ := f w le_rfl
    · exact ⟨z,e.trans b,left_at v⟩
    have zr := e.trans (b.trans k)
    exact ⟨z,e.trans b,right_at ((a.compare_split c lev cap inc (zr.trans rp)
      (Value.down _ zr t.1)).mpr v)⟩

end Continuum.FiniteHeight.Raised
end
