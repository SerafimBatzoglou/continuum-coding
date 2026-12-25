import Continuum.LongPaths

/-! # Covering the old nodes with at most theta paths through a limit -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}

variable {B : Levels P θ ρ} {R : Index ρ → P → Prop}

variable {D : I → Iio h → Value P} {Y : I → Iio h → Path P ρ} {u v : Iio h}

variable {H : Hits P θ (Iio h)}

def fallback (B : Levels P θ ρ) (h : Index ρ) (x y : Path P ρ) : Path P ρ :=
  let V := Value.close (fun q => Reaches q h B x)
  fun i => (V ⊓ x i) ⊔ (Vᶜ ⊓ y i)

theorem fallback_agree (m : Reaches p h B x) (y : Path P ρ) :
    Agree p h x (fallback B h x y) := by
  intro i _ q l
  have v : (Value.close (fun z => Reaches z h B x)).atCond q :=
    fun r d => ⟨r,le_rfl,m.down (d.trans l)⟩
  constructor
  · exact fun u => left_at ⟨v,u⟩
  intro u
  apply Value.regular
  intro r d
  obtain ⟨s,k,t|t⟩ := u r d
  · exact ⟨s,k,t.2⟩
  exact False.elim (t.1 s le_rfl (Value.down _ (k.trans d) v))

theorem fallback_valid (m : Reaches p h B y) (x : Path P ρ) :
    Reaches p h B (fallback B h x y) := by
  let V := Value.close (fun z => Reaches z h B x)
  intro i t
  apply Through.dense
  intro q l
  obtain ⟨r,d,v|v⟩ := V.casesAt q
  · obtain ⟨s,k,g⟩ := v r le_rfl
    exact ⟨s,k.trans d,(g.change (fallback_agree g y)) i t⟩
  have e : Agree r h y (fallback B h x y) := by
    intro j _ s k
    constructor
    · exact fun g => right_at ⟨Value.down _ k v,g⟩
    intro g
    apply Value.regular
    intro u b
    obtain ⟨z,w,n|n⟩ := g u b
    · exact False.elim (v z (w.trans (b.trans k)) n.1)
    exact ⟨z,w,n.2⟩
  exact ⟨r,d,((m.down (d.trans l)).change e) i t⟩

def Covers (p : P) (h : Index ρ) (B : Levels P θ ρ) (T : Level P θ ρ) :=
  ∀ i < h, Equal p i (B i) T

theorem cover (g : Normal p h B) (s : Resources P θ ρ) (ne : Nonempty (Iio h)) :
    ∃ T, Covers p h B T := by
  have := Index.nonempty s.inf
  choose y valid extends' using fun (u : Iio h) (a : Index θ) =>
    cofinal g s (u := u) (Through.entry p u.val (B u.val) a)
  obtain ⟨H⟩ := s.cover h
  obtain ⟨f,onto⟩ := index_list (Iteration.ListName.prod s.inf (mk_ord_toType θ).le
    (mk_ord_toType θ).le)
  obtain ⟨u⟩ := ne
  obtain ⟨b⟩ := Index.nonempty s.inf
  let Y (a : Index θ × Index θ) (i : Index ρ) := H.select (fun v => y v a.2 i) a.1
  let T := fun c => fallback B h (Y (f c)) (y u b)
  refine ⟨T,fun i t => Equal.of_entries (fun a => fallback_valid (valid u b) (Y (f a)) i t) ?_⟩
  intro a q l
  let j : Iio h := ⟨i,t⟩
  obtain ⟨r,k,v,e⟩ := H.onto j q
  obtain ⟨c,d⟩ := onto (v,a)
  have eq : Agree r h (Y (f c)) (y j a) := by
    rw [d]
    exact fun i _ z w => H.eval (Value.down _ w e) _
  have w := ((valid j a).down (k.trans l)).change eq.symm
  exact ⟨r,k,c,((extends' j a).down (k.trans l)).trans
    ((eq.symm.trans (fallback_agree w _)).cut t.le)⟩

end Continuum.Preparation.Batch.Grove
end
