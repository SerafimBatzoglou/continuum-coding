import SingularParamOrders
noncomputable section
namespace Singular.Wide.Param
open Continuum Language Cardinal Godel Read
open Language.Matrix (add add_none add_some)
open Ranks (I listing)
variable {κ : Cardinal.{0}} {α : Type} {a x y m w b r : Z}

abbrev Space (κ : Cardinal.{0}) := Height.H (Order.succ κ)

def point (inf : ℵ₀ ≤ κ) : Space κ :=
  ⟨κ.ord.toZFSet,smallOrd inf (ZFSet.isOrdinal_toZFSet _)
    ((Ordinal.card_toZFSet _).trans (card_ord κ)).le⟩
def omega (inf : ℵ₀ ≤ κ) : Space κ :=
  ⟨Ordinal.omega0.toZFSet,smallOrd inf (ZFSet.isOrdinal_toZFSet _)
    (((Ordinal.card_toZFSet _).trans Ordinal.card_omega0).le.trans inf)⟩
def Holds (inf : ℵ₀ ≤ κ) := phi.holds (Rel (Tickets.Small κ)) (point inf)
def Good (κ : Cardinal.{0}) (a : Z) := Valid queries κ.ord.toZFSet (site κ) a
def Source (κ : Cardinal.{0}) (a x : Z) :=
  ∃ r, Tickets.Small κ r ∧ ClassOf ∅ r ∧ Recipe.value a r = x

theorem origin {t : Z} (h : run Recipe.origin ∅ r r t) : ClassOf ∅ r := by
  have v := ((Recipe.originEval ..).mp h).2
  obtain ⟨b,_,M,_,_,_,⟨o,_,_,_,_,tr⟩,k⟩ := (coversEval _ _ _ _).mp v
  exact ⟨b,o,stageUnique tr o ▸ k⟩

theorem source {t : Z} (sm : Tickets.Small κ t)
    (h : run Recipe.receipt a x x t) : Source κ a x := by
  unfold run at h
  simp only [Recipe.receipt,Recipe.resultM,Recipe.core,Language.Matrix.eval_ex,
    Language.Matrix.eval_and,applyEval,Recipe.originEval,Recipe.meaning,add_some,add_none,
    belongs,slots] at h
  obtain ⟨_,_,_,_,r,hr,⟨rfl,o⟩,_,_,_,_,_,_,g⟩ := h
  exact ⟨r,Height.down sm hr,origin ((Recipe.originEval ..).mpr ⟨rfl,o⟩),Recipe.unique g⟩

theorem recover (v : α → Z) (k m a x y w : α)
    (eq : v k = κ.ord.toZFSet) (small : Tickets.Small κ (v w))
    (h : (Shared.joint queries Recipe.receipt k m a x y w).eval belongs v) :
    Good κ (v a) ∧ (Good κ (v x) ∧ Good κ (v y) → v x = v y) ∧ Source κ (v a) (v x) := by
  simp only [Shared.joint,Language.Matrix.eval_ex,applyEval,run,Shared.marker,Code.empty,
    Language.Matrix.eval_all,Language.Matrix.eval_neg,Language.Matrix.eval_eq,
    not_true_eq_false,Language.Matrix.eval_and,checkEval,Shared.comparison,validEval,
    Language.Matrix.eval_imp,add_none,add_some,belongs,empty_iff,slots,eq,and_assoc] at h
  obtain ⟨_,_,_,_,b,hb,rfl,o,⟨_,_,_,_,t⟩,d,j,e⟩ := h
  have em : v m = site κ := stageUnique t o
  rw [em] at d j
  exact ⟨d,j,source (Height.down small hb) e⟩

def ReplyAt (κ : Cardinal.{0}) (Y x y : Z) :=
  ∃ z a, z ⊆ Ordinal.omega0.toZFSet ∧ z ∉ Y ∧ Good κ a ∧
    (Good κ x ∧ Good κ y → x = y) ∧ Source κ a x

theorem replies {inf : ℵ₀ ≤ κ} (h : Holds inf) (Y x y : Space κ) :
    ReplyAt κ Y.val x.val y.val := by
  let q : Test → Space κ := Sum.elim (fun i => if i then Y else omega inf)
    (fun i => if i then y else x)
  obtain ⟨p,t⟩ := h q
  let v := Subtype.val ∘ Sum.elim (Sum.elim (fun _ : Unit => point inf) q) p
  have val : phi.body.eval belongs v := (Language.Matrix.absolute (closedAt _) _ _).mp t
  rw [phi,Language.Matrix.eval_imp,Language.Matrix.eval_omega,FiniteHeight.omega_inV] at val
  obtain ⟨⟨z,u⟩,j⟩ := val rfl
  refine ⟨(p .real).val,(p .index).val,?_,u,?_⟩
  · exact (Language.Matrix.eval_subset _ _ _ _).mp z
  · exact recover v _ _ _ _ _ _ rfl (p .witness).property j

end Singular.Wide.Param
end
