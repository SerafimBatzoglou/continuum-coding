import Continuum.RaisedRestrictValues

/-! # Composing the subset enumeration with a decoder inside H -/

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

open FiniteHeight.Entry (CoverSlots)

def composeBody (φ ψ : Existential FiniteHeight.Entry) : Language.Matrix CoverSlots :=
  let a : FiniteHeight.Entry → CoverSlots := fun i => .inl (some i)
  (Prefix.atRow φ (a .k) (a .b) (.inr 0) (.inr 1)).and
    (Prefix.atRow ψ (a .k) (.inr 0) (a .x) (.inr 2))

theorem compose_body (m : ℕ) (b x bag : Obj P) (t : Fin 3 → Obj P) :
    let v := Sum.elim (add (entry (topSet P m) b x) bag) t
    truth (composeBody φ ψ) v =
      checksRow m φ b (t 0) (t 1) ⊓ checksRow m ψ (t 0) x (t 2) := by
  intro v
  rw [composeBody,Compiled.t_and,prefix_row,prefix_row]
  rfl

theorem compose_value (m : ℕ) (b x : Obj P) :
    rowCert m (FiniteHeight.Entry.comp φ ψ) b x =
      ⨆ y : Entry m P, rowCert m φ b y.val ⊓ rowCert m ψ y.val x := by
  apply Value.ext
  intro p
  constructor
  · intro h
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,d,w,g⟩ := (some_at ..).mp h q l
    obtain ⟨s,k,t,a⟩ := packed_vec _ (composeBody φ ψ) w.property g r le_rfl
    rw [compose_body (φ := φ) (ψ := ψ) m b x w.val (objects t)] at a
    exact ⟨s,k.trans d,t 0,pick_at (t 1) a.1,pick_at (t 2) a.2⟩
  · intro h
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,d,y,g,f⟩ := (some_at ..).mp h q l
    obtain ⟨s,k,w,a⟩ := (some_at ..).mp g r le_rfl
    obtain ⟨v,e,u,t⟩ := (some_at ..).mp f s k
    let T : Fin 3 → Entry m P := ![y,w,u]
    have small : Packed (width m) (family (objects T)) := Packed.of_family (infinite m) _
      (mk_lt_aleph0.le.trans (infinite m)) (fun j => (T j).property)
    refine ⟨v,e.trans (k.trans d),⟨_,small⟩,give_vec (f := composeBody φ ψ) (objects T) id rfl ?_⟩
    rw [compose_body (φ := φ) (ψ := ψ) m b x _ (objects T ∘ id)]
    exact ⟨Value.down _ e a,t⟩

def resolved (G : NodeAt (m+1) → Obj P → Value P) (ψ : Existential FiniteHeight.Entry)
    (i : NodeAt (m+1)) (x : Obj P) :=
  x ∈ᴮ domain (width m) P ⊓ ⨆ y : Entry m P, G i y.val ⊓ rowCert m ψ y.val x

theorem Certified.checked (c : Certified p G φ) (l : q ≤ p) :
    (rowCert m φ (atOrd P m i).val x).atCond q ↔ (G i x).atCond q := by
  constructor
  · intro h
    apply Value.regular
    intro r d
    obtain ⟨s,k,w,t⟩ := (some_at ..).mp h r d
    exact ⟨s,k,c.sound i x w.val s (k.trans (d.trans l)) t⟩
  · intro h
    apply (some_at ..).mpr
    intro r d
    obtain ⟨s,k,y,w,e,t⟩ := c.give i x q l h r d
    exact ⟨s,k,w,check_congr (eq_refl _ _) (eq_flip e) t⟩

variable {n : ℕ} {G : NodeAt (n+2) → Obj P → Value P}

theorem Certified.compose (c : Certified p G φ) (basis : Batch.Basis P n 0) :
    Certified p (resolved G ψ) (FiniteHeight.Entry.restrict (FiniteHeight.Entry.comp φ ψ)) := by
  constructor
  · intro i x w q l h
    obtain ⟨b,t⟩ := restrict_read basis h
    rw [compose_value] at t
    refine ⟨b,(some_at ..).mpr ?_⟩
    intro r d
    obtain ⟨s,k,y,g,u⟩ := (some_at ..).mp t r d
    exact ⟨s,k.trans le_rfl,y,(c.checked (k.trans (d.trans l))).mp g,u⟩
  · intro i x q l h r d
    obtain ⟨s,k,y,g,u⟩ := (some_at ..).mp h.2 r d
    obtain ⟨t,o,z,b,e⟩ := small_local (infinite (n+1)) h.1 s (k.trans d)
    let j := atOrd P (n+1) i
    have a : (rowCert (n+1) (FiniteHeight.Entry.comp φ ψ) j.val z).atCond t := by
      rw [compose_value]
      exact pick_at y ⟨Value.down _ o ((c.checked (k.trans (d.trans l))).mpr g),
        rowCert_congr (eq_refl _ _) e (Value.down _ o u)⟩
    obtain ⟨v,f,w,mw⟩ := (some_at ..).mp a t le_rfl
    obtain ⟨W,hw⟩ := restrict_give basis (φ := FiniteHeight.Entry.comp φ ψ) j ⟨z,b⟩ w mw
    exact ⟨v,f.trans (o.trans k),⟨z,b⟩,W,Value.down _ f e,hw⟩

end Continuum.FiniteHeight.Raised
end
