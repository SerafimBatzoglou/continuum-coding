import OmegaAD.Stamp

/-! Final primality from the concrete mixed order, closure points
and the two chain/decision bounds. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Cardinal Value StationaryName OmegaAD.Tree Neutral.Long BooleanTest Logic
variable {e : Table} {T : I → Ground} {B : J → Page} {W : Program}

def Written (e : Table) (T : I → Ground) (B : J → Page) (W : Program) (i : J) :=
  let _ := W.before i
  ∃ C : Code (active e T (request (B i) i)) (request (B i) i), W i = C.order

theorem valid (h : ∀ i, Written e T B W i) : W.Valid := by
  intro i
  let _ := W.before i
  obtain ⟨C,d⟩ := h i
  rw [d]
  exact C.law

theorem killed (v : W.Valid) (i : J) (w : Written e T B W i)
    (j : @Quiet (Prior i) (W.before i)) (cp : @ClosurePoints ℵ₁ Final W.last) :
    let _ := W.last
    let _ := W.before i
    let R := request (B i) i
    let π := (W.initCut v i).map
    ∀ p : Final, (active e T R).atCond (π.proj p) →
      (Sus (single (liftRel π R))).atCond p → False := by
  intro _ _ R π p act sus
  let _ := W.last
  let _ := W.before i
  obtain ⟨C,eq⟩ := w
  obtain ⟨f,onto⟩ := exists_surjective_nat ℚ
  let D (n : ℕ) (b : I) (x : Vec ℕ 1) (q : Final) :=
    x 0 = 0 ∧ ∃ y : Sheet (Prior i), C.Stamp (q.view i) y ∧ b ≤ y.ht ∧ y.pay b 0 = f n
  have mono (n) : Persistent (D n) := by
    rintro a x q r l ⟨u,y,k,d,z⟩
    exact ⟨u,y,C.persists (by rw [← eq]; exact l i trivial) k,d,z⟩
  have high : High (fun b x q => ∃ n, D n b x q) p := by
    intro q l a
    have m := Value.down _ (π.mono l) act
    obtain ⟨z,d,y,f',g⟩ := C.cover j (T (nat 0)) (q.view i) m m.1 (inc a)
    obtain ⟨n,u⟩ := onto (y.pay (inc a) 0)
    rw [← eq] at d
    exact ⟨q.splice z,Run.splice_le v q z d,_,inc_higher a,fun _ => 0,n,rfl,y,
      by rwa [Plan.at_splice],f',u.symm⟩
  obtain ⟨q,l,n,g⟩ := high_color cp mono high
  have leg : ∀ b x r, D n b x r → Labels b x := by
    intro _ _ _ h t _
    rw [Subsingleton.elim t 0]
    exact h.1
  obtain ⟨r,_,a,b,_,x,y,⟨hx,z,vz,k,e'⟩,⟨hy,t,vt,m,h⟩,u⟩ :=
    meet_of_sus sus true q l (D n) (mono n) leg g
  change (R a (x 0) b (y 0)).atCond (r.view i).1 at u
  rw [hx,hy] at u
  exact (C.strict vz vt k m u).ne (e'.trans h.symm)

theorem prime (co : Cofinal B) (h : ∀ i, Written e T B W i)
    (j : ∀ i, @Quiet (Prior i) (W.before i))
    (cc : @ChainCondition (Order.succ ℵ₁) Final W.last)
    (cp : @ClosurePoints ℵ₁ Final W.last) : (let _ := W.last; Primal e T Final) := by
  let _ := W.last
  intro _ R p normal sus
  let v := valid h
  obtain ⟨i,rfl⟩ := scheduled v co cc R
  let _ := W.before i
  let π := (W.initCut v i).map
  let A := request (B i) i
  have n : (Rel.normal A).atCond (π.proj p) := by
    change (pull π (Rel.normal A)).atCond p
    rw [pl_normal]
    exact normal
  have b : ∃ q ≤ π.proj p, receives e T A q := by
    by_contra! no
    exact killed v i (h i) (j i) cp p ⟨n,descend_sus π sus,no⟩ sus
  obtain ⟨q,l,u⟩ := b
  exact lift_receives π u l

end OmegaAD.CS
