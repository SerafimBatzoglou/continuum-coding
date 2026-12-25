import Continuum.LocalCompression
import Flypitch4.Zfc

/-! # A transitive cover of all subnames with at most κ slots -/

noncomputable section
open scoped Flypitch
namespace Continuum.SmallName
open Cardinal Language Value

variable {κ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P]
open scoped bSet
open bSet
variable {p q : P}

def ClosedFamily {I : Type} (g : I → Obj P) :=
  ∀ i, ∀ j : (g i).type, ∃ k, g k = (g i).func j

theorem subtree (inf : ℵ₀ ≤ κ) (a : SmallName κ P) :
    ∃ (I : Type), #I ≤ κ ∧ ∃ g : I → Obj P, ClosedFamily g ∧ ∃ j, g j = a.interpretation := by
  induction a with
  | node D h b x ih =>
    choose I sz g sub top eq using ih
    let B := Unit ⊕ (Σ i, I i)
    let f : B → Obj P := Sum.elim (fun _ => (node D h b x).interpretation)
      (fun t => g t.1 t.2)
    have bound : #(Σ i, I i) ≤ κ := by
      rw [mk_sigma]
      exact (sum_le_mk_mul_iSup _).trans
        ((mul_le_mul' h (ciSup_le' sz)).trans_eq (mul_eq_self inf))
    refine ⟨B,?_,f,?_,.inl (),rfl⟩
    · rw [mk_sum,Cardinal.lift_id,Cardinal.lift_id]
      exact (add_le_add (mk_le_aleph0.trans inf) bound).trans_eq (add_eq_self inf)
    · rintro (_|⟨i,k⟩) j
      · change D at j
        exact ⟨.inr ⟨j,top j⟩,eq j⟩
      · obtain ⟨l,hl⟩ := sub i k j
        exact ⟨.inr ⟨i,l⟩,hl⟩

variable {I : Type}

theorem closed_transitive (g : I → Obj P) (h : ClosedFamily g) (p : P) :
    TransitiveAt (family g) p := by
  intro x y q _ hx hy
  apply (family_mem ..).mpr
  intro r rq
  obtain ⟨s,sr,i,eq⟩ := (family_mem ..).mp hx r rq
  have mem := mem_subst (eq_refl y s) eq ((y ∈ᴮ x).down (sr.trans rq) hy)
  obtain ⟨u,us,j,_,e⟩ := (raw_member ..).mp mem s le_rfl
  obtain ⟨k,hk⟩ := h i j
  exact ⟨u,us.trans sr,k,by rwa [hk]⟩

theorem pair_eq {x y u v : Obj P} (h : (bSet.pair x y =ᴮ bSet.pair u v).atCond p) :
    (x =ᴮ u).atCond p ∧ (y =ᴮ v).atCond p :=
  ⟨(eq_of_eq_pair_left (x := x) (y := y) (v := u) (w := v)) p h,
   (eq_of_eq_pair_right (x := x) (y := y) (v := u) (w := v)) p h⟩

theorem pair_of_eq {x y u v : Obj P} (hx : (x =ᴮ u).atCond p) (hy : (y =ᴮ v).atCond p) :
    (bSet.pair x y =ᴮ bSet.pair u v).atCond p :=
  le_cone.mp (pair_congr (le_cone.mpr hx) (le_cone.mpr hy))

theorem explicit_cover (g : I → Obj P) (e : I ↪ Index κ) (p : P) :
    CoveredAt κ (family g) (family fun i => bSet.pair (g i) (slot P (e i))) p := by
  let F := fun i => bSet.pair (g i) (slot P (e i))
  refine ⟨?_,?_⟩
  · intro x q _ hx r rq
    obtain ⟨s,sr,i,h⟩ := (family_mem ..).mp hx r rq
    exact ⟨s,sr,e i,mem_subst (pair_of_eq (eq_flip h) (eq_refl _ _))
      (eq_refl _ _) (family_entry F i s)⟩
  · intro x y l q _ _ _ hx hy
    apply (x =ᴮ y).regular
    intro r rq
    obtain ⟨s,sr,i,hi⟩ := (family_mem ..).mp hx r rq
    obtain ⟨t,ts,j,hj⟩ := (family_mem ..).mp hy s (sr.trans rq)
    obtain ⟨ex,ei⟩ := pair_eq hi
    obtain ⟨ey,ej⟩ := pair_eq hj
    have eq := e.injective ((slot_eq ei).symm.trans (slot_eq ej))
    subst j
    exact ⟨t,ts.trans sr,eq_trans ((x =ᴮ g i).down ts ex) (eq_flip ey)⟩

theorem family_cover (g : I → Obj P) (small : #I ≤ κ) (p : P) :
    ∃ f, CoveredAt κ (family g) f p := by
  obtain ⟨e⟩ : Nonempty (I ↪ Index κ) := (le_def _ _).mp
    (small.trans_eq (mk_ord_toType _).symm)
  exact ⟨_,explicit_cover g e p⟩

theorem cover_of_domain (inf : ℵ₀ ≤ κ) (x : Obj P)
    (h : (x ∈ᴮ domain κ P).atCond p) : HereditaryAt κ x p := by
  intro q qp
  obtain ⟨r,rq,j,e⟩ := (family_mem ..).mp h q qp
  obtain ⟨I,sz,g,cl,i,eq⟩ := subtree inf j.name
  obtain ⟨f,hf⟩ := family_cover g sz r
  refine ⟨r,rq,family g,f,?_,closed_transitive g cl r,hf⟩
  rw [← show g i = j.name.interpretation from eq] at e
  exact mem_subst (eq_flip e) (eq_refl _ _) (family_entry g i r)

theorem domain_characterization (inf : ℵ₀ ≤ κ) (cap : Collects κ P) (x : Obj P) (p : P) :
    (x ∈ᴮ domain κ P).atCond p ↔ HereditaryAt κ x p :=
  ⟨cover_of_domain inf x,domain_local inf cap x⟩

end Continuum.SmallName
end
