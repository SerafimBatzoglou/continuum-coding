import SingularWired
/-! Construction of the small order for the variable-height book. This
entry point assembles the combinatorics independently of its syntax. -/
noncomputable section
namespace SingularProduct.Moving
open Continuum Cardinal Value Set SmallName Fol
variable {κ : Cardinal.{0}} {S : Scale κ} {T : Table κ}
    {Q : Type} [Preorder Q] [Nonempty Q]

structure Result (S : Scale κ) (T : Table κ) (e : Wiring κ Q (Columns κ)) : Prop where
  present : Nonempty (Stage S T e)
  size : #(Stage S T e) ≤ Order.succ κ
  zfc : ∀ _inst : Nonempty (Stage S T e),
    Fol.all_forced_in ⊤ (_root_.V (Value (Stage S T e))) ZFC
  regular : ∀ ρ, RegularHeight ρ → #Q < ρ → RegularIn ρ (Stage S T e)
  exact : (select e).Exact S T
  onto : ∀ s : Sep Q, Function.Surjective (startProjection s S T e).proj
  columns : ∀ p : Stage S T e, ∀ x y : Index κ, x ≠ y → ∃ q ≤ p, ∃ n,
    (((select e).stored S T).bit (e (.inr (x,n)))).atCond q ∧
    (((select e).stored S T).bit (e (.inr (y,n))))ᶜ.atCond q

theorem result (L : Singular.LocalGround κ) (g : Sound T)
    (sm : #Q ≤ S.width 0) (e : Wiring κ Q (Columns κ)) :
    Result S T e := by
  have q := sm.trans (S.wideLt 0).le
  have x := columnSize S.infκ
  exact ⟨inhabited S T e,(select e).small (ground L) g q x S,
    fun _ => SmallName.models _,fun _ r f => (select e).regular (ground L) g q x r f S,
    (select e).exact L g sm,fun s => ontoStart s S T e,distinct⟩

omit [Nonempty Q] in
theorem model {e : Wiring κ Q (Columns κ)} (r : Result S T e) (c : #Q ≤ ℵ₀) :
    Model (Stage S T e) := by
  let _ := r.present
  have h : AllReg (Stage S T e) := fun _ g => r.regular _ g (c.trans_lt g.unct)
  exact ⟨r.present,bot_lt_top,r.zfc _,keepsCard h,keepsCof h⟩

theorem construct (L : Singular.LocalGround κ) (g : Sound T)
    (s : κ.IsSingular) (c : κ.ord.cof = ℵ₀) (sm : #Q < κ) :
    ∃ S : Scale κ, #Q < S.width 0 ∧ ∃ e : Wiring κ Q (Columns κ), Result S T e := by
  obtain ⟨S,b⟩ := late s c sm
  have t : #Q < S.width 0 := b.trans_lt (Order.lt_succ _)
  obtain ⟨e⟩ := wire S.infκ sm.le (columnSize S.infκ)
  exact ⟨S,t,e,result L g t.le e⟩

theorem uniform (L : Singular.LocalGround κ) (input : Published κ)
    (s : κ.IsSingular) (c : κ.ord.cof = ℵ₀) :
    ∃ T : Table κ, Sound T ∧
      (∃ S : Scale κ, ∃ e : Wiring κ Unit (Columns κ), Result S T e ∧ Model (Stage S T e)) ∧
      ∀ R : Type, ∀ _ord : Preorder R, ∀ _non : Nonempty R, #R < κ →
        ∃ S : Scale κ, #R < S.width 0 ∧ ∃ e : Wiring κ R (Columns κ), Result S T e := by
  obtain ⟨T,g⟩ := table (ground L) input
  have u : #Unit ≤ ℵ₀ := mk_lt_aleph0.le
  obtain ⟨S,_,e,r⟩ := construct L g s c (u.trans_lt (c.symm.trans_lt s.cof_ord_lt))
  exact ⟨T,g,⟨S,e,r,model r u⟩,fun _ _ _ b => construct L g s c b⟩

end SingularProduct.Moving
end
