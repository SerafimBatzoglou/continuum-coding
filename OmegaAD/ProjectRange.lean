import OmegaAD.ProjectedValue

/-! Projection on arbitrary names, local on the Boolean algebra,
with a separate free track. -/
noncomputable section
open scoped Flypitch bSet
namespace OmegaAD.Projection.BV
open Continuum Value Language Logic Forcing SmallName SmallName.Internal Model Space
variable {P : Type} [Preorder P] [Nonempty P] {p : P} {k : ℕ}
  {X Y b h : Obj P} {C : Bits} {e : Table}

theorem contained (z : Forcing.Name P) (p : P) : (write z ⊆ᴮ K P).atCond p := by
  rw [K,slots]
  exact (Coordinates.contained (Boolean.pts P) z).ge p trivial

omit [Nonempty P] in
theorem local_decode (n : ℕ) (A B : Forcing.Name P) :
    Equal A B ≤ Equal (decode n A) (decode n B) := by
  intro p m
  refine eq_at.mpr fun q l i => ?_
  simp only [decode,track,Read,some_at]
  exact ⟨fun t r k => by
    obtain ⟨s,g,j,v⟩ := t r k
    exact ⟨s,g,j,(eq_at.mp m s (g.trans (k.trans l)) _).mp v⟩,
    fun t r k => by
    obtain ⟨s,g,j,v⟩ := t r k
    exact ⟨s,g,j,(eq_at.mp m s (g.trans (k.trans l)) _).mpr v⟩⟩

theorem get_subst (n : ℕ) (m : (X =ᴮ Y).atCond p) : (get n X =ᴮ get n Y).atCond p := by
  apply eq_write.mpr
  apply local_decode n (trace X) (trace Y) p
  apply eq_at.mpr
  intro q l i
  exact ⟨mem_subst (eq_refl _ _) (Value.down _ l m),
    mem_subst (eq_refl _ _) (Value.down _ l (eq_flip m))⟩

def lines (C : Bits) (b h : Obj P) (z : Forcing.Name P) : ℕ → Forcing.Name P
  | 0 => check P C
  | 1 => trace b
  | 2 => trace h
  | _ => z

def label (e : Table) (C : Bits) (b h : Obj P) (z : Forcing.Name P) :=
  push e (braid (lines C b h z))

variable (R : Rel k)

def rangeValue (b : Obj P) :=
  ⨆ X : Obj P, (X ∈ᴮ family R P) ⊓ (get 1 X =ᴮ b)

def projection (b : Obj P) :=
  (b ⊆ᴮ K P) ⊓ ⨆ h : Obj P, (h ⊆ᴮ K P) ⊓ relates R b h

theorem forward (b : Obj P) : rangeValue R b ≤ projection R b := by
  apply iSup_le
  intro X p t
  rw [inf_at,member,eval] at t
  have y : (b ⊆ᴮ K P).atCond p := by
    rw [← power_mem]
    have k : (get 1 X ∈ᴮ powers P).atCond p := by rw [power_mem]; exact contained _ _
    exact mem_subst t.2 (eq_refl _ _) k
  exact ⟨y,(le_iSup (fun h : Obj P => (h ⊆ᴮ K P) ⊓ relates R b h) (get 2 X)) p ⟨contained _ _,subst R t.2 (eq_refl _ _) t.1.2⟩⟩

variable (s : CS.Sound P) (d : Designated e C P)
include s d

theorem reads (b h : Obj P) (z : Forcing.Name P) (n : ℕ) :
    decode n (label e C b h z) = lines C b h z n := by
  rw [decode,label,read s d.covers,extract]

theorem extend (mb : (b ⊆ᴮ K P).atCond p) (mh : (h ⊆ᴮ K P).atCond p)
    (r : (relates R b h).atCond p) (z : Forcing.Name P) :
    (write (label e C b h z) ∈ᴮ family R P).atCond p ∧
    (get 1 (write (label e C b h z)) =ᴮ b).atCond p ∧ decode 3 (label e C b h z) = z := by
  have g (n : ℕ) : get n (write (label e C b h z)) = write (lines C b h z n) := by
    rw [get,trace,write,Coordinates.trace_write,reads s d]
  have m : members false (label e C b h z) = ⊤ := by
    apply Space.member s d.covers d
    exact extract _ 0
  rw [member,eval,g,g]
  exact ⟨⟨m.ge p trivial,subst R (unpack mb) (unpack mh) r⟩,eq_flip (unpack mb),reads s d _ _ _ 3⟩

theorem range_eq (b : Obj P) : rangeValue R b = projection R b := by
  refine le_antisymm (forward R b) ?_
  intro p a
  apply (some_at ..).mpr
  intro q l
  obtain ⟨r,k,h,u,v⟩ := (some_at ..).mp a.2 q l
  have m := extend R s d (Value.down _ (k.trans l) a.1) u v (check P ∅)
  exact ⟨r,k,_,m.1,m.2.1⟩

end OmegaAD.Projection.BV
