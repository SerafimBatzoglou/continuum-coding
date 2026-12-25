import Continuum.RaisedRowComposition

/-! # Transferring the certified enumeration to every object in H -/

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

variable {κ μ : Cardinal.{0}} {ψ : Existential FiniteHeight.Entry}

def smallDomain (m : ℕ) (x : Obj P) := x ∈ᴮ domain (width m) P

/-- A formula for a surjection from the power set onto H. The three
conditions concern all names on all subcones. -/
structure DecodesAt (p : P) (m : ℕ) (ψ : Existential FiniteHeight.Entry) : Prop where
  total : ∀ y : Entry m P, ∀ q ≤ p, (powerDomain m y.val).atCond q →
    (⨆ x : Entry m P, rowCert m ψ y.val x.val).atCond q
  single : ∀ (y x z : Entry m P), ∀ q ≤ p, (powerDomain m y.val).atCond q →
    (rowCert m ψ y.val x.val).atCond q → (rowCert m ψ y.val z.val).atCond q →
    (x.val =ᴮ z.val).atCond q
  onto : ∀ x : Entry m P,
    (⨆ y : Entry m P, powerDomain m y.val ⊓ rowCert m ψ y.val x.val).atCond p

theorem DecodesAt.unique (a : DecodesAt p m ψ) (l : q ≤ p)
    {u : Entry m P} (sub : (powerDomain m u.val).atCond q)
    (hx : (smallDomain m x).atCond q) (hz : (smallDomain m z).atCond q)
    (f : (rowCert m ψ u.val x).atCond q) (g : (rowCert m ψ u.val z).atCond q) :
    (x =ᴮ z).atCond q := by
  apply Value.regular
  intro r d
  obtain ⟨s,k,b,t,e⟩ := small_local (infinite m) hx r d
  obtain ⟨v,j,c,o,w⟩ := small_local (infinite m) hz s (k.trans d)
  have vq := j.trans (k.trans d)
  have eq := Value.down _ j e
  have h := a.single u ⟨b,t⟩ ⟨c,o⟩ v (vq.trans l) (Value.down _ vq sub)
    (rowCert_congr (eq_refl _ _) eq (Value.down _ vq f))
    (rowCert_congr (eq_refl _ _) w (Value.down _ vq g))
  exact ⟨v,j.trans k,eq_trans eq (eq_trans h (eq_flip w))⟩

theorem DecodesAt.list (a : DecodesAt p m ψ) (cap : CollectsAt (width m) P)
    (h : ListAt p (powerDomain m) G) : ListAt p (smallDomain m) (resolved G ψ) := by
  constructor
  · intro i x y q _ g e
    refine ⟨mem_subst e (eq_refl _ _) g.1,(some_at ..).mpr ?_⟩
    intro r d
    obtain ⟨s,k,u,b,c⟩ := (some_at ..).mp g.2 r d
    exact ⟨s,k,u,b,rowCert_congr (eq_refl _ _) (Value.down _ (k.trans d) e) c⟩
  · intro i x z q l f g
    apply Value.regular
    intro r d
    obtain ⟨s,k,u,b,c⟩ := (some_at ..).mp f.2 r d
    obtain ⟨v,o,w,t,e⟩ := (some_at ..).mp g.2 s (k.trans d)
    have vq := o.trans (k.trans d)
    have vp := vq.trans l
    have u' := Value.down _ o b
    have eq := h.single i w.val u.val v vp t u'
    exact ⟨v,o.trans k,a.unique vp (u := u) (h.valid i _ _ vp u')
      (Value.down _ vq f.1) (Value.down _ vq g.1) (Value.down _ o c)
      (rowCert_congr eq (eq_refl _ _) e)⟩
  · exact fun _ _ _ _ b => b.1
  · intro i
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,d,x,b⟩ := (some_at ..).mp (h.supply i) q l
    have rp := d.trans l
    have sub := h.valid i x r rp b
    let y := write ((points P m).trace x)
    have g := h.ext i _ y.val r rp b (local_set sub)
    obtain ⟨s,k,z,t⟩ := (some_at ..).mp (a.total y r rp (write_sub _ _)) r le_rfl
    exact ⟨s,k.trans d,z.val,z.property.in_domain_at (infinite m) cap le_rfl _,
      pick_at y ⟨Value.down _ k g,t⟩⟩
  · intro x q l b
    apply (some_at ..).mpr
    intro r d
    obtain ⟨s,k,z,t,e⟩ := small_local (infinite m) b r d
    obtain ⟨v,o,y,g,c⟩ := (some_at ..).mp (a.onto ⟨z,t⟩) s (k.trans (d.trans l))
    have vq := o.trans (k.trans d)
    obtain ⟨w,j,i,f⟩ := (some_at ..).mp (h.onto _ v (vq.trans l) g) v le_rfl
    exact ⟨w,j.trans (o.trans k),i,Value.down _ (j.trans vq) b,
      pick_at y ⟨f,rowCert_congr (eq_refl _ _) (eq_flip (Value.down _ (j.trans o) e))
        (Value.down _ j c)⟩⟩
  · obtain ⟨X,v,o⟩ := h.large
    refine ⟨X,fun j => ?_,o⟩
    have e := local_set (v j)
    exact mem_subst (eq_flip e) (eq_refl _ _)
      ((write _).property.in_domain_at (infinite m) cap le_rfl p)

variable {n : ℕ} {F : Language.Matrix (Params (n+1))}

theorem DecodesAt.good (a : DecodesAt p (n+1) ψ) (s : Batch.Basis P n 0)
    (u : ListAt p (powerDomain (n+1)) (powerRow F)) :
    GoodAt p (smallDomain (n+1)) (resolved (powerRow F) ψ) true (Pointed.composite F ψ) := by
  have cap := s.collect _ le_rfl
  have h := a.list cap u
  apply h.good ((power_certified s).compose s) s.levels cap
  intro x y q _ u v
  rw [hereditary_eq s] at u v
  exact ⟨fun _ => ⟨u,v⟩,fun _ => trivial⟩

end Continuum.FiniteHeight.Raised
end
