import Continuum.CoverPaths

/-! # Listing all paths at a short limit by names for their cofinal restrictions -/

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

def Limit (h : Index ρ) := ∀ i < h, ∃ j < h, i < j

theorem list_paths (s : Resources P θ ρ) (lim : Limit h) (sh : Short θ h)
    (B : Levels P θ ρ) :
    ∃ T : Level P θ ρ, ∀ q, ∀ x, Reaches q h B x → Through q h T x := by
  obtain ⟨S,sz,sub,cov⟩ := sh
  have above (i : Iio h) : ∃ j : S, i.val < j.val := by
    obtain ⟨k,d,e⟩ := lim _ i.property
    obtain ⟨j,m,l⟩ := cov k d
    exact ⟨⟨j,m⟩,e.trans_le l⟩
  choose u v using above
  obtain ⟨L,_,all⟩ := s.maps sz
  let T : Level P θ ρ := fun a i =>
    if w : i < h then
      traceBit (L a (u ⟨i,w⟩)) (B (u ⟨i,w⟩).val · i)
    else ⊥
  refine ⟨T,fun q x g r d => ?_⟩
  obtain ⟨G,f,z⟩ := choose_labels (t := fun j : S => j.val) (B := fun j => B j.val)
    (fun j => g j.val (sub _ j.property))
  -- Choose the entire sequence on the requested subcone.
  obtain ⟨w,k,b,y⟩ := all G r
    ⟨fun j => Value.down _ d (f.total j),fun z m => f.single z (m.trans d)⟩
  refine ⟨w,k,b,?_⟩
  intro i t
  let j := u ⟨i,t⟩
  rw [show T b i = traceBit (L b j) (B j.val · i) by
    simp only [T,dite_eq_left t,j]]
  intro o r'
  constructor
  · intro m
    apply Value.regular
    intro r'' d'
    obtain ⟨z',k',c,g'⟩ := (some_at ..).mp (f.total j) r''
      (d'.trans (r'.trans (k.trans d)))
    have zw := k'.trans (d'.trans r')
    have bit := (z j c z' g' i (v ⟨i,t⟩) z' le_rfl).mp (Value.down _ (k'.trans d') m)
    exact ⟨z',k',pick_at c ⟨(y j c z' zw).mpr g',bit⟩⟩
  intro m
  apply Value.regular
  intro r'' d'
  obtain ⟨z',k',c,g',bit⟩ := (some_at ..).mp m r'' d'
  have g'' := (y j c z' (k'.trans (d'.trans r'))).mp g'
  exact ⟨z',k',(z j c z' g'' i (v ⟨i,t⟩) z' le_rfl).mpr bit⟩



theorem full_cap (g : Normal p h B) (s : Resources P θ ρ) (lim : Limit h) (sh : Short θ h)
    (defaultPath : Reaches p h B x) : ∃ T, Covers p h B T ∧ CompleteAt p h T := by
  obtain ⟨A,all⟩ := list_paths s lim sh B
  let T := fun a => fallback B h (A a) x
  have valid (a) := fallback_valid defaultPath (A a)
  have total (q) (z) (m : Reaches q h B z) : Through q h T z := by
    intro r d
    obtain ⟨u,k,a,e⟩ := all q z m r d
    have v := (m.down (k.trans d)).change e
    exact ⟨u,k,a,e.trans (fallback_agree v x)⟩
  have cov : Covers p h B T := by
    intro i t
    apply Equal.of_entries (fun a => valid a i t)
    intro a
    obtain ⟨y,m,v⟩ := cofinal g s (u := ⟨i,t⟩) (Through.entry p i (B i) a)
    exact ((total p y m).cut t.le).change v.symm
  exact ⟨T,cov,fun q l z f =>
    total q z (fun i t => (cov i t q l z).mpr (f i t))⟩

theorem cap (g : Normal p h B) (s : Resources P θ ρ) (lim : Limit h) :
    ∃ T, Covers p h B T ∧ Good p h T := by
  have ex : ∃ T, Covers p h B T ∧ (Short θ h → CompleteAt p h T) := by
    by_cases e : Nonempty (Iio h)
    · obtain ⟨T,w⟩ := cover g s e
      by_cases sh : Short θ h
      · obtain ⟨a⟩ := Index.nonempty s.inf
        have z : Reaches p h B (T a) := fun i t =>
          (w i t p le_rfl _).mpr (Through.entry _ _ _ _)
        obtain ⟨U,m,d⟩ := full_cap g s lim sh z
        exact ⟨U,m,fun _ => d⟩
      exact ⟨T,w,fun v => False.elim (sh v)⟩
    obtain ⟨a⟩ := Index.nonempty s.inf
    exact ⟨B h,fun i t => False.elim (e ⟨⟨i,t⟩⟩),
      fun _ _ _ _ _ q _ => ⟨q,le_rfl,a,fun i t => False.elim (e ⟨⟨i,t⟩⟩)⟩⟩
  obtain ⟨T,w,v⟩ := ex
  refine ⟨T,w,fun i l sh => ?_⟩
  rcases l.eq_or_lt with rfl|lt
  · exact v sh
  exact ((g.good i lt).change (w i lt)) i le_rfl sh

end Continuum.Preparation.Batch.Grove
end
