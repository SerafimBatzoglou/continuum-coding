import SingularRange
/-! All ordinal pairs, even when the first forcing changes cardinals.
The equivalences are local at every condition of the concrete small order. -/
noncomputable section
namespace SingularProduct.Moving
open Continuum Cardinal Set Value Preparation.Batch
variable {κ : Cardinal.{0}} {S : Scale κ} {T : Table κ} {Q R : Type}
    [Preorder Q] [Preorder R] {e : Wiring κ Q (Columns κ)}

def Relative (π : Projection R Q) :=
  ∀ α β : Ordinal.{0}, ∀ p : R,
    (Bound.onto α β p ↔ Bound.onto α β (π.proj p)) ∧
    (Bound.cof α β p ↔ Bound.cof α β (π.proj p))

theorem shortClosed (g : Sound T) (S : Scale κ) :
    Through (S.prev 0) (Full (Row S (rows S T) (selected S))) := by
  intro I f sz dir
  have cl (n : ℕ) : Through (S.prev 0) (Row S (rows S T) (selected S) n) :=
    localClosed ((Order.lt_succ (S.prev 0)).trans_le (S.increasing.monotone (Nat.zero_le n)))
      (S.reg n) (S.htInf n) (fun i _ => (forest S T g).closed n i)
  have d (n : ℕ) : Directed (· ≥ ·) (fun i => f i n) := by
    intro i j
    obtain ⟨k,a,b⟩ := dir i j
    exact ⟨k,a n,b n⟩
  choose t m using fun n => cl n _ sz (d n)
  exact ⟨t,fun i n => m n i⟩

theorem smallRange {I J Y : Type} {r : J → Y → Prop} {p : Stage S T e}
    (g : Sound T) (z : #Q < S.width 0) (b : #I ≤ S.prev 0) (h : Bound.Possible I r p) :
    Bound.Possible I r p.out.2.1 := by
  let π := View.project ((select e).produce S T).fields
  obtain ⟨f,fn,m⟩ := Bound.up (p := p.out) π h
  obtain ⟨u,d,a⟩ := Bound.low (p := p.out.1) (q := p.out.2.1) (c := p.out.2.2)
    fn (S.inf 0) (shortClosed g S) b (Order.lt_succ_iff.mp z)
  exact ⟨u,d,fun j => a (r j) (m j)⟩

theorem relative (g : Sound T) (z : #Q < S.width 0) (s : Sep Q) (r : Result S T e) :
    Relative (startProjection s S T e) := by
  intro α β p
  have small {J : Type} {R : J → β.ToType → Prop}
      (b : #α.ToType ≤ S.prev 0) (u : Bound.Possible α.ToType R p) :=
    smallRange g z b u
  have big (b : S.prev 0 < #α.ToType) : ℵ₀ ≤ #α.ToType ∧ #Q ≤ #α.ToType :=
    ⟨(S.inf 0).trans b.le,(Order.lt_succ_iff.mp z).trans b.le⟩
  refine ⟨⟨?_,Bound.up _⟩,⟨?_,Bound.up _⟩⟩
  · intro h
    rcases le_or_gt (#α.ToType) (S.prev 0) with k|k
    · exact small k h
    exact Bound.largeOnto r.regular (big k).1 (big k).2 h p.out.2.1
  · intro h
    rcases le_or_gt (#α.ToType) (S.prev 0) with k|k
    · exact small k h
    exact Bound.largeCof r.regular (big k).1 (big k).2 h p.out.2.1

theorem everyBase (L : Singular.LocalGround κ) (g : Sound T)
    (s : κ.IsSingular) (c : κ.ord.cof = ℵ₀) [Nonempty Q] (sm : #Q < κ) :
    ∃ S : Scale κ, #Q < S.width 0 ∧ ∃ e : Wiring κ Q (Columns κ),
      Result S T e ∧ ∀ d : Sep Q, Relative (startProjection d S T e) := by
  obtain ⟨S,b,e,r⟩ := construct L g s c sm
  exact ⟨S,b,e,r,fun d => relative g b d r⟩

theorem arbitrarySmall (L : Singular.LocalGround κ) (g : Sound T)
    (s : κ.IsSingular) (c : κ.ord.cof = ℵ₀) [Nonempty Q] (sm : #Q < κ) :
    ∃ S : Scale κ, ∃ e : Wiring κ (Base Q) (Columns κ),
      Result S T e ∧ Relative (startProjection (separated Q) S T e) := by
  have : Nonempty (Base Q) := Nonempty.map (baseProjection Q).proj inferInstance
  obtain ⟨S,_,e,r,d⟩ := everyBase L g s c ((baseSmall Q).trans_lt sm)
  exact ⟨S,e,r,d (separated Q)⟩

end SingularProduct.Moving
end
