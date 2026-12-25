import Continuum.KnasterProjection
import Continuum.ClosedPoints

/-! # Histories of quotient conditions over a closed first forcing -/

noncomputable section
namespace Continuum.Projection
open Cardinal Set Value

variable {ρ κ μ : Cardinal.{0}} {P R I S : Type} [Preorder P] [Preorder R] [Preorder S]
    {π : Projection R P}

/-- Every bounded history can be continued below any common first
condition, including an independently chosen strengthening at a limit. -/
def ClosedOver (π : Projection R P) (ρ : Cardinal.{0}) :=
  ∀ (i : Index ρ) (f : Iio i → R), Antitone f → ∀ p : P, (∀ j, p ≤ π.proj (f j)) →
    ∃ r : R, π.proj r ≤ p ∧ ∀ j, r ≤ f j

theorem ClosedOver.closed (h : π.ClosedOver ρ) (cl : ShortClosed ρ P) : ShortClosed ρ R := by
  intro i f a
  obtain ⟨p,l⟩ := cl i (π.proj ∘ f) (π.mono.comp_antitone a)
  obtain ⟨r,_,m⟩ := h i f a p l
  exact ⟨r,m⟩

theorem ClosedOver.comp {σ : Projection S R} {τ : Projection S P}
    (g : π.ClosedOver ρ) (h : σ.ClosedOver ρ)
    (eq : ∀ s, τ.proj s = π.proj (σ.proj s)) : τ.ClosedOver ρ := by
  intro i f a p k
  simp only [eq] at k
  obtain ⟨r,l,e⟩ := g i (σ.proj ∘ f) (σ.mono.comp_antitone a) p k
  obtain ⟨s,m,t⟩ := h i f a r e
  exact ⟨s,(eq s).le.trans ((π.mono m).trans l),t⟩

theorem left_closed (P : Type) [Preorder P] (cl : ShortClosed ρ S) :
    (left P S).ClosedOver ρ := by
  intro i f a p k
  obtain ⟨y,m⟩ := cl i (fun j => (f j).2) (fun _ _ l => (a l).2)
  exact ⟨(p,y),le_rfl,fun j => ⟨k j,m j⟩⟩

variable (π : Projection R P) (x : R) (D : Index ρ → R → Prop)

/-- A labelled antichain in the first forcing. -/
structure Row (π : Projection R P) (x : R) (D : R → Prop) where
  dom : Set P
  anti : dom.Pairwise Incompatible
  pred : ∀ p ≤ π.proj x, ∃ q ∈ dom, Compatible p q
  val : dom → R
  active : ∀ p, p.val ≤ π.proj (val p)
  below : ∀ p, val p ≤ x
  hits : ∀ p, D (val p)

variable {π x D}

def Row.Follows {A B : R → Prop} (v : π.Row x A) (u : π.Row x B) :=
  ∀ (p : v.dom) (q : u.dom), Compatible p.val q.val → v.val p ≤ u.val q

def History (i : Index ρ) (H : ∀ j : Iio i, π.Row x (D j.val)) :=
  ∀ j k, j < k → (H k).Follows (H j)

theorem align (reg : RegularHeight ρ) (cl : ShortClosed ρ P)
    {i : Index ρ} (H : ∀ j : Iio i, π.Row x (D j.val)) (p : P) (l : p ≤ π.proj x) :
    ∃ q ≤ p, ∃ a : ∀ j, (H j).dom, ∀ j, q ≤ (a j).val := by
  obtain ⟨q,k,g⟩ := Preparation.Batch.together reg cl (Index.small i) p
    (fun j r => ∃ a : (H j).dom, r ≤ a.val) (by
      intro j u m
      obtain ⟨v,b,t,e,f⟩ := (H j).pred u (m.trans l)
      exact ⟨t,e,⟨v,b⟩,f⟩) (fun _ _ _ m h => h.imp fun _ => m.trans)
  choose a ha using g
  exact ⟨q,k,a,ha⟩



theorem next_row (reg : RegularHeight ρ) (cl : ShortClosed ρ P) (over : π.ClosedOver ρ)
    (dense : ∀ i r, r ≤ x → ∃ s ≤ r, D i s)
    (i : Index ρ) (H : ∀ j : Iio i, π.Row x (D j.val)) :
    ∃ w : π.Row x (D i), History i H → ∀ j, w.Follows (H j) := by
  let Good (p : P) (r : R) := p ≤ π.proj r ∧ r ≤ x ∧ D i r ∧
    (History i H → ∀ j (a : (H j).dom), Compatible p a.val → r ≤ (H j).val a)
  let U := {p | ∃ r, Good p r}
  have many (p : P) (l : p ≤ π.proj x) : ∃ q ≤ p, q ∈ U := by
    obtain ⟨q,k,a,e⟩ := align reg cl H p l
    let f (j : Iio i) := (H j).val (a j)
    have start : ∃ r ≤ x, π.proj r ≤ q ∧ (History i H → ∀ j, r ≤ f j) := by
      by_cases h : History i H ∧ Nonempty (Iio i)
      · have anti : Antitone f := by
          intro j t u
          rcases u.eq_or_lt with rfl|lt
          · exact le_rfl
          · exact h.1 j t lt (a t) (a j) ⟨q,e t,e j⟩
        obtain ⟨r,d,g⟩ := over i f anti q (fun j => (e j).trans ((H j).active _))
        obtain ⟨j⟩ := h.2
        exact ⟨r,(g j).trans ((H j).below _),d,fun _ => g⟩
      · obtain ⟨r,d,u⟩ := π.lift x q (k.trans l)
        exact ⟨r,d,u,fun ok j => (h ⟨ok,⟨j⟩⟩).elim⟩
    obtain ⟨r,rx,rq,g⟩ := start
    obtain ⟨s,sr,b⟩ := dense i r rx
    have sq := (π.mono sr).trans rq
    refine ⟨π.proj s,sq.trans k,s,le_rfl,sr.trans rx,b,?_⟩
    rintro h j u ⟨t,ts,tu⟩
    have eq : u = a j := Subtype.ext (by
      by_contra ne
      exact (H j).anti u.property (a j).property ne ⟨t,tu,ts.trans (sq.trans (e j))⟩)
    exact eq.symm ▸ sr.trans (g h j)
  obtain ⟨T,sub,anti,pred⟩ := antichain U
  choose v hv using fun p : T => sub p.property
  have total (p : P) (l : p ≤ π.proj x) : ∃ q ∈ T, Compatible p q := by
    obtain ⟨q,k,h⟩ := many p l
    obtain ⟨r,m,s,u,w⟩ := pred q h
    exact ⟨r,m,s,u.trans k,w⟩
  exact ⟨⟨T,anti,total,v,fun _ => (hv _).1,fun _ => (hv _).2.1,
    fun _ => (hv _).2.2.1⟩,fun good j p => (hv p).2.2.2 good j⟩



/-- A single coherent choice of responses in the quotient for all ρ
requirements. A stronger first condition can decide any bounded part. -/
theorem history (reg : RegularHeight ρ) (cl : ShortClosed ρ P) (over : π.ClosedOver ρ)
    (dense : ∀ i r, r ≤ x → ∃ s ≤ r, D i s) :
    ∃ H : ∀ i, π.Row x (D i), ∀ j k, j < k → (H k).Follows (H j) := by
  choose next ok using next_row reg cl over dense
  let H := wellFounded_lt.fix (C := fun i : Index ρ => π.Row x (D i))
    (fun i prev => next i (fun j => prev j.val j.property))
  have eq (i) : H i = next i (fun j => H j.val) := WellFounded.fix_eq _ _ _
  have aux (k : Index ρ) : ∀ j < k, (H k).Follows (H j) := by
    induction k using WellFounded.induction (wellFounded_lt (α := Index ρ)) with
    | h k ih =>
      intro j e
      rw [eq k]
      exact ok k (fun i => H i.val) (fun a b => ih b.val b.property a.val) ⟨j,e⟩
  exact ⟨H,fun j k h => aux k j h⟩

end Continuum.Projection
end
