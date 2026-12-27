import OmegaAD.Flat

noncomputable section
namespace OmegaAD.FS
open Continuum Forcing Selection Set Cardinal
variable {p q r : Raw} {A B : Set J} {i : J} {S U : Rules}

theorem agree_cut (u : dom p ∩ dom q ⊆ A) (l : r ≤ cut p A) (m : r ≤ cut q A) :
    Partial.Agree p q := by
  intro x h
  have a := u ⟨⟨x,h.1,rfl⟩,⟨x,h.2,rfl⟩⟩
  have t : r.val x = p.val x := (l x ((Partial.restrict_iff _).mpr ⟨h.1,a⟩)).trans
    ((cut_le p A) x ((Partial.restrict_iff _).mpr ⟨h.1,a⟩)).symm
  exact t.symm.trans ((m x ((Partial.restrict_iff _).mpr ⟨h.2,a⟩)).trans
    ((cut_le q A) x ((Partial.restrict_iff _).mpr ⟨h.2,a⟩)).symm)

theorem extend_valid {x y k} (v : Valid S p) (l : q ≤ p)
    (a : p.val (i,x) = some k) (b : p.val (i,y) = some k) :
    ∃ r ∈ S i x y, dom r ⊆ Iio i ∧ q ≤ r := by
  obtain ⟨r,h,d,m⟩ := v i x y k a b
  exact ⟨r,h,d,l.trans m⟩

theorem dom_join (u : dom p ⊆ B) (v : dom q ⊆ B) : dom (Partial.union p q) ⊆ B := by
  rintro _ ⟨x,h,rfl⟩
  exact (Partial.used h).elim (fun a => u ⟨_,a,rfl⟩) (fun a => v ⟨_,a,rfl⟩)

theorem splice (p q : Stage S B) (r : Stage S A) (sub : A ⊆ B)
    (u : dom p.val ∩ dom q.val ⊆ A)
    (l : r.val ≤ cut p.val A) (m : r.val ≤ cut q.val A) :
    ∃ w : Stage S B, w ≤ p ∧ w ≤ q ∧ w.val ≤ r.val := by
  let t := Partial.union p.val q.val
  let z := Partial.union r.val t
  have t₁ : t ≤ p.val := Partial.left _ _
  have t₂ : t ≤ q.val := Partial.right (agree_cut u l m)
  have rt : r.val ≤ cut t A := by
    intro x h
    obtain ⟨b,c⟩ := (Partial.restrict_iff _).mp h
    apply Eq.trans _ ((cut_le t A) x h)
    rcases Partial.used b with j|j
    · have e := (Partial.restrict_iff (Prod.fst ⁻¹' A) (p := p.val)).mpr ⟨j,c⟩
      exact (l x e).trans (((cut_le p.val A) x e).symm.trans (t₁ x j).symm)
    · have e := (Partial.restrict_iff (Prod.fst ⁻¹' A) (p := q.val)).mpr ⟨j,c⟩
      exact (m x e).trans (((cut_le q.val A) x e).symm.trans (t₂ x j).symm)
  have g : z ≤ r.val := Partial.left _ _
  have h : z ≤ t := Partial.right (agree_cut (fun _ a => r.property.2 a.1)
    (cut_le r.val A) rt)
  refine ⟨⟨z,?_,dom_join (r.property.2.trans sub) (dom_join p.property.2 q.property.2)⟩,
    h.trans t₁,h.trans t₂,g⟩
  intro i x y k a b
  by_cases j : i ∈ A
  · have f (x : Node) (e : z.val (i,x) = some k) : r.val.val (i,x) = some k :=
      (Partial.cases e).elim id fun d => Partial.mono rt (cut_val.mpr ⟨d,j⟩)
    exact extend_valid r.property.1 g (f x a) (f y b)
  · have f (x : Node) (e : z.val (i,x) = some k) : t.val (i,x) = some k :=
      (Partial.cases e).resolve_left fun d => j (r.property.2 (used d))
    rcases Partial.cases (f x a) with ax|ax <;> rcases Partial.cases (f y b) with by'|by'
    · exact extend_valid p.property.1 (h.trans t₁) ax by'
    · exact (j (u ⟨used ax,used by'⟩)).elim
    · exact (j (u ⟨used by',used ax⟩)).elim
    · exact extend_valid q.property.1 (h.trans t₂) ax by'

def project (S : Rules) (sub : A ⊆ B) (init : IsLowerSet A) :
    Projection (Stage S B) (Stage S A) where
  proj p := ⟨cut p.val A,p.property.1.cut init,cut_dom _ _⟩
  mono _ _ h := cut_mono h _
  lift p r h := by
    have d : dom (empty S B).val ⊆ A := (empty S A).property.2
    obtain ⟨w,l,_,g⟩ := splice p (empty S B) r sub (fun _ a => d a.2) h
      (le_trans (le_top (a := r.val)) (cut_le _ _))
    exact ⟨w,l,cut_below r.property.2 g⟩

end OmegaAD.FS
