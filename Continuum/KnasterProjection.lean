import Continuum.QuotientChain

/-! # Knaster thinning that respects any prescribed common first condition -/

noncomputable section
namespace Continuum.Projection
open Cardinal Set Value

variable {ρ κ μ : Cardinal.{0}} {P R I S : Type} [Preorder P] [Preorder R] [Preorder S]
    {π : Projection R P}

def JoinOver (π : Projection R P) (x y : R) :=
  ∀ p ≤ π.proj x, p ≤ π.proj y → ∃ z ≤ x, z ≤ y ∧ π.proj z ≤ p

def OverKnaster (π : Projection R P) (ρ : Cardinal.{0}) :=
  ∀ {I : Type} (f : I → R), ρ ≤ #I →
    ∃ T : Set I, ρ ≤ #T ∧ ∀ i ∈ T, ∀ j ∈ T, JoinOver π (f i) (f j)

theorem OverKnaster.total (h : π.OverKnaster ρ) (base : PairKnaster ρ P) : PairKnaster ρ R := by
  intro I f big
  obtain ⟨U,u,a⟩ := h f big
  obtain ⟨T,t,b⟩ := base (fun i : U => π.proj (f i.val)) u
  refine ⟨Subtype.val '' T,by rwa [mk_image_eq Subtype.val_injective],?_⟩
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  obtain ⟨p,k,l⟩ := b i hi j hj
  obtain ⟨z,y,x,_⟩ := a _ i.property _ j.property p k l
  exact ⟨z,y,x⟩

theorem OverKnaster.chain (h : π.OverKnaster ρ) (base : ChainCondition ρ P) :
    ChainCondition ρ R := by
  intro f
  obtain ⟨U,u,a⟩ := h f (mk_ord_toType _).ge
  obtain ⟨i,j,n,p,k,l⟩ := base.many (fun i : U => π.proj (f i.val)) u
  obtain ⟨z,y,x,_⟩ := a _ i.property _ j.property p k l
  exact ⟨i.val,j.val,fun e => n (Subtype.ext e),z,y,x⟩

theorem OverKnaster.quotient (h : π.OverKnaster ρ) (reg : RegularHeight ρ)
    (cl : ShortClosed ρ P) : π.QuotientCC ρ := by
  intro p X act conflict
  by_contra! bad
  let D (a : Index ρ) (q : P) := ∃ i x, a ≤ i ∧ q ≤ π.proj x ∧ (X i x).atCond q
  have dense (a q) (l : q ≤ p) : ∃ r ≤ q, D a r := by
    obtain ⟨r,k,i,x,g,b⟩ := bad q l a
    obtain ⟨s,d,u⟩ := act r (k.trans l) i x g _ le_rfl
    exact ⟨s,d.trans k,i,x,b,u,Value.down _ d g⟩
  obtain ⟨q,dec,ok⟩ := cl.sequence p D dense
  choose i x l sub m using fun a => (ok a).2
  have co : IsCofinal (range i) := fun a => ⟨_,mem_range_self a,l a⟩
  have big := reg.cof_eq.ge.trans (Order.cof_le co)
  choose f hf using fun a : range i => a.property
  obtain ⟨T,t,g⟩ := h (fun a => x (f a)) big
  have inf : T.Infinite := fun fin =>
    (lt_aleph0_iff_set_finite.mpr fin).not_ge (reg.unct.le.trans t)
  obtain ⟨a,ha,b,hb,n⟩ := inf.nontrivial
  obtain ⟨k,u,v⟩ := dec.directed_ge (f a) (f b)
  obtain ⟨z,za,zb,w⟩ := g a ha b hb _ (u.trans (sub _)) (v.trans (sub _))
  have diff : i (f a) ≠ i (f b) := by rw [hf,hf]; exact fun e => n (Subtype.ext e)
  exact conflict _ (w.trans (ok k).1) _ _ diff _ _
    (Value.down _ (w.trans u) (m _)) (Value.down _ (w.trans v) (m _)) z za zb
    (le_cone.mp le_rfl)



/-- Forget the right coordinate of a ground product. -/
def left (P S : Type) [Preorder P] [Preorder S] : Projection (P × S) P where
  proj := Prod.fst
  mono _ _ h := h.1
  lift r p l := ⟨(p,r.2),⟨l,le_rfl⟩,le_rfl⟩

theorem left_knaster (P : Type) [Preorder P] (h : PairKnaster ρ S) :
    (left P S).OverKnaster ρ := by
  intro I f big
  obtain ⟨t,k,g⟩ := h (Prod.snd ∘ f) big
  refine ⟨t,k,?_⟩
  intro i hi j hj x xi xj
  obtain ⟨y,yi,yj⟩ := g i hi j hj
  exact ⟨(x,y),⟨xi,yi⟩,⟨xj,yj⟩,le_rfl⟩

theorem OverKnaster.comp {σ : Projection S R} {τ : Projection S P}
    (g : π.OverKnaster ρ) (h : σ.OverKnaster ρ)
    (eq : ∀ s, τ.proj s = π.proj (σ.proj s)) : τ.OverKnaster ρ := by
  intro I f big
  obtain ⟨U,u,a⟩ := h f big
  obtain ⟨T,t,b⟩ := g (fun i : U => σ.proj (f i.val)) u
  refine ⟨Subtype.val '' T,by rwa [mk_image_eq Subtype.val_injective],?_⟩
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ p pi pj
  rw [eq] at pi pj
  obtain ⟨r,k,l,m⟩ := b i hi j hj _ pi pj
  obtain ⟨z,y,x,w⟩ := a _ i.property _ j.property r k l
  exact ⟨z,y,x,(eq _).le.trans ((π.mono w).trans m)⟩

end Continuum.Projection
end
