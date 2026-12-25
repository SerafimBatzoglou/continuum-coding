import Continuum.KeyLabels

/-! # A positive witness on the Boolean value of a single requested tag -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points mono strict)
open FiniteHeight.Tower (inf regular)
open Iteration.Prescribe (compose)
variable {P R E : Type} [Preorder P] [Preorder R] {m : ℕ}

open Iteration (Plan)
open Iteration.Prescribe (LabelsAt Combined FinitePart)
open Iteration.Final (Output K Address length)
open StationaryName
variable {G : Arithmetic (base 0) (base 1)}
    {U : Stems m 1 P} {X : Cells 1 P} {W : Cells m P}

open Iteration.Prescribe
open FiniteHeight.Tower.Syntax (mu)
variable {p : P} {π : Projection P ArrayOrder} {t : Addresses → Mu}

open Test SmallName
variable {V : Type} {i : Mu} {g : Kappa ↪ V} {x : Kappa → Real P}

theorem positive_on (size : #V ≤ ℵ_ 2) (ρ : Projection P (A (V × Mu)))
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) {u : V → Mu}
    (tagged : ∀ v, u (g v) = i) {a : Value P} (h : a.atCond p)
    (display : ∀ q, a.atCond q → ∀ b c d, Distinct b c d → ∀ n,
      (columns (x b) (x c) (x d) n).atCond q ↔
        (splitLabels u {g b,g c,g d} n).atCond (ρ.proj q)) :
    NamedWitness i x p := by
  obtain ⟨r,eq⟩ := (Presented.presents_iff _ _).mp (Tags.represents i)
  refine ⟨PermutationAt.constant p r,?_⟩
  intro δ q l
  obtain ⟨e⟩ := palette ch δ
  refine ⟨q,le_rfl,_,paint_colors size ρ e g q,?_⟩
  rintro s k ⟨v,f,t,y,j,bad⟩
  let E := fun b c d => a ⊓ edges x δ b c d
  have hb : NamedCopy (Tags.rep i) (PermutationAt.constant p r) E
      (fun i j => pull ρ (painted e (g i) j)) s :=
    ⟨v,f,t,y,j,fun _ _ _ _ _ _ _ d w m n o =>
      ⟨a.down (d.trans (k.trans l)) h,bad _ _ _ _ _ _ _ d w m n o⟩⟩
  obtain ⟨b,z,inj,m,copy⟩ := projectedCopy size hb
  rw [eq] at copy
  have pref : PrefixColors (z ∘ g) δ (fun w => e (fun j => z (g w) j.val)) :=
    fun _ _ h j l => congrFun (e.injective h) ⟨j,l⟩
  refine excludes_mono (Tags.properG i) (Tags.avoid (Tags.represents i)) pref ?_ copy
  intro c d w dist same lo
  by_contra no
  have D : Distinct (g c) (g d) (g w) :=
    ⟨g.injective.ne dist.1,g.injective.ne dist.2.1,g.injective.ne dist.2.2⟩
  obtain ⟨ν,_,split,val⟩ := Labels.nonfree_label u z inj (tagged c) (tagged d) (tagged w) D no
  obtain ⟨q,l,yes,hit⟩ := lo
  obtain ⟨s,k,hs⟩ := split_value u D size m inj
  obtain ⟨v,e,j⟩ := ρ.lift q s (k.trans l)
  apply split
  apply same
  apply localLow (Labels.real_codes ν) _ (Value.down _ e hit)
  intro r o n
  rw [display _ (a.down (o.trans e) yes) c d w dist n,← val]
  exact hs _ ((ρ.mono o).trans j) _



theorem lit_lift (ρ : Projection R P) (X : Cells 1 P) (j : Points 1) (b : Bool) :
    lit (keyName (pullCells ρ X) j) b = pull ρ (lit (keyName X j) b) := by
  have k : keyName (pullCells ρ X) j = pull ρ (keyName X j) := by
    by_cases h : ∃ a, FiniteHeight.Tower.triple 1 a = j
    · obtain ⟨⟨u,v,c⟩,rfl⟩ := h
      rw [key_cell,key_cell]
      rfl
    · simp only [keyName,Function.extend_apply' _ _ _ h]
      exact Value.ext fun _ => Iff.rfl
  rw [k]
  cases b with
  | true => rfl
  | false =>
    apply Value.ext
    intro r
    constructor
    · intro h q l a
      obtain ⟨s,e,d⟩ := ρ.lift r q l
      exact h s e (Value.down (keyName X j) d a)
    · exact fun h s e a => h _ (ρ.mono e) a

theorem requested_test (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (π : Projection P ArrayOrder)
    (ρ : Projection R (Combined (keyLabels π X))) (j : Points 1) (b : Bool) :
    pull (compose ρ (Combined.prior _)) (lit (keyName X j) b) ≤
      BooleanTest.Eval.test R (addressTag j b) := by
  let g : Kappa ↪ Addresses := ⟨fun y => (j,y),fun _ _ h => congrArg Prod.snd h⟩
  let u := fun _ : Addresses => addressTag j b
  let z := fun v => liftReal ρ (Combined.real (keyLabels π X) (g v))
  let δ := compose ρ (Combined.prior _)
  intro p h
  apply (BooleanTest.Eval.test_at _).mpr
  refine fun q l => ⟨q,le_rfl,z,positive_on vertex_size (compose δ π) ch
    (g := g) (u := u) (fun _ => rfl) (Value.down (pull δ (lit (keyName X j) b)) l h) ?_⟩
  intro r k c d e dist n
  have D : Distinct (g c) (g d) (g e) :=
    ⟨g.injective.ne dist.1,g.injective.ne dist.2.1,g.injective.ne dist.2.2⟩
  unfold z
  rw [columns_pull,Combined.column _ _ _ _ D]
  apply keyLabels_at (p := δ.proj r) (π := π) (X := X) (t := u)
  intro v m
  simp only [mem_insert_iff,mem_singleton_iff] at m
  rcases m with rfl|rfl|rfl <;> exact marked_at.mpr ⟨b,rfl,k⟩

theorem Bottom.positive (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (π : Projection P ArrayOrder)
    {t : TreesAt G U} (D : Plan (Program t (keyLabels π X))) (j : Points 1) (b : Bool) :
    lit (keyName (pullCells (start D) X) j) b ≤ BooleanTest.Eval.test D.Cond (addressTag j b) := by
  rw [lit_lift]
  exact requested_test ch π (X := X) (compose D.initial (Projection.left _ _)) j b

end Continuum.Preparation
end
