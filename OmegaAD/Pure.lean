import OmegaAD.StageTruth

/-! Evaluation of the named rows at the trivial algebra. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Value Set OmegaAD.Tree OmegaAD.Spec Neutral.Long
variable {A : Ground} {P : Type} [Preorder P]

def checkScroll (Γ : Promise A) : Scroll Unit where
  start := Γ.start
  dim := Γ.dim
  row a := Mix.Name.pure ⟨Γ.family a,Γ.small a⟩

theorem checkScroll_inj (A : Ground) : Function.Injective (checkScroll (A := A)) := by
  intro Γ Δ e
  have s : Γ.start = Δ.start := congrArg Scroll.start e
  have d : Γ.dim = Δ.dim := congrArg Scroll.dim e
  have b : Γ.family = Δ.family := by
    funext a
    have m : (checkScroll Γ).Row a () ⟨Γ.family a,Γ.small a⟩ := rfl
    rw [e] at m
    exact congrArg (fun z : Leaf => z.val)
      (show (⟨Δ.family a,Δ.small a⟩ : Leaf) = ⟨Γ.family a,Γ.small a⟩ from m).symm
  cases Γ
  cases Δ
  congr

theorem pure_eq {X : Type} {n : Mix.Name Unit X} {x}
    (h : (n.val x).atCond ()) : n = Mix.Name.pure x := by
  have e : n.val = (Mix.Name.pure x).val := by
    funext y
    apply Value.ext
    rintro ⟨⟩
    change (n.val y).atCond () ↔ x = y
    exact ⟨n.single () x y h,fun t => t ▸ h⟩
  cases n
  exact congrArg (fun f => f) (by congr)

theorem good_check (Γ : Promise A) : (checkScroll Γ).Good (A.name Unit) () := by
  refine ⟨Γ.pos,?_,?_⟩
  · intro q _ a u h
    obtain rfl := (show (⟨Γ.family a,Γ.small a⟩ : Leaf) = u from h)
    exact ⟨Γ.blank a,Γ.live a,Γ.disperses a,Γ.shape a⟩
  intro q _ a b m k u v i j f e
  obtain rfl := (show (⟨Γ.family a,Γ.small a⟩ : Leaf) = u from i)
  obtain rfl := (show (⟨Γ.family b,Γ.small b⟩ : Leaf) = v from j)
  have d : f = A.anc a b := funext (fun x => (A.anc_of (e x)).symm)
  rw [d]
  exact Γ.coherent a b m k.le

theorem good_iff (u : Scroll Unit) :
    u.Good (A.name Unit) () ↔ ∃ Γ : Promise A, checkScroll Γ = u := by
  refine ⟨?_,by rintro ⟨Γ,rfl⟩; exact good_check Γ⟩
  intro g
  have read (a) : ∃ t, u.Row a () t := by
    obtain ⟨⟨⟩,_,t,m⟩ := (u.row a).total ()
    exact ⟨t,m⟩
  choose f h using read
  let Γ : Promise A := {
    start := u.start
    dim := u.dim
    pos := g.pos
    family := fun a => (f a).val
    blank := fun a => (g.valid _ le_rfl _ _ (h a)).blank
    small := fun a => (f a).property
    live := fun a => (g.valid _ le_rfl _ _ (h a)).live
    disperses := fun a => (g.valid _ le_rfl _ _ (h a)).disperses
    shape := fun a => (g.valid _ le_rfl _ _ (h a)).shape
    coherent := by
      intro a b t k
      rcases k.eq_or_lt with rfl|l
      · have m : Word.map (A.anc a a) = id := by
          funext w
          rw [show A.anc a a = id from funext (A.anc_self _)]
          rfl
        simp [m]
      exact g.coherent _ le_rfl a b t l _ _ (h a) (h b) (A.anc a b)
        (fun x => A.pred_below l (Segment.label ((Pattern.zero_le _).trans_lt l) x)) }
  have m : (checkScroll Γ).row = u.row := funext fun a => (pure_eq (h a)).symm
  refine ⟨Γ,?_⟩
  change Scroll.mk u.start u.dim (checkScroll Γ).row = u
  rw [m]

theorem same_iff {Γ Δ : Scroll Unit} : Same Γ Δ () ↔ Γ = Δ := by
  refine ⟨fun t => ?_,by rintro rfl; exact Same.refl _ _⟩
  have e : Γ.row = Δ.row := by
    funext a
    obtain ⟨⟨⟩,_,u,i⟩ := (Γ.row a).total ()
    obtain ⟨⟨⟩,_,v,j⟩ := (Δ.row a).total ()
    obtain rfl := t.agree a () le_rfl _ _ i j
    exact (pure_eq i).trans (pure_eq j).symm
  obtain ⟨z,y,_⟩ := t
  cases Γ
  cases Δ
  congr

end OmegaAD.CS
