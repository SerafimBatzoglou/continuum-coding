import OmegaAD.Union

/-! A single induction handles every successor and limit target.
Intermediate heights enumerate the target, possibly with repetitions.
The promises of the starting condition are kept exactly. -/
noncomputable section
namespace OmegaAD.Spec
open Set OmegaAD.Tree
variable {T : Ground} {δ : I}

def Reach (T : Ground) (δ : I) : Prop :=
  ∀ p : Cond T, p.ht ≤ δ → ∀ c ≥ δ, ∀ s : Caps ℕ, s.Finite →
    Room (p.value c) s → ∃ q ≤ p, q.ht = δ ∧ q.book = p.book ∧ Room (q.value c) s

def To (T : Ground) (δ : I) : Prop :=
  ∀ p : Cond T, p.ht < δ → ∃ q ≤ p, q.ht = δ ∧ q.book = p.book

theorem cover (h : To T δ) : Reach T δ := by
  intro p u c l s f m
  rcases u.eq_or_lt with rfl|u
  · exact ⟨p,le_rfl,rfl,rfl,m⟩
  obtain ⟨q,g,rfl,d⟩ := h p u
  obtain ⟨ε,k,w,b⟩ := margin s f (fun t => t.2 - p.value c t.1)
    (fun t j => sub_pos.mpr (m t j))
  refine ⟨_,Cond.compress_le g k w,rfl,d,?_⟩
  intro t j
  have leg : Label c t.1 :=
    fun z => ((Pattern.zero_le _).not_gt ((u.trans_le l).trans_eq z)).elim
  have v := Cond.capped g k w u (T.anc q.ht c t.1)
  rw [p.at_anc u.le l leg] at v
  exact v.trans_le (le_sub_iff_add_le'.mp (b t j))

def jobs (B : Set (Promise T)) (δ : I) : Set (Test (Cond T) ℕ) :=
  ⋃ Γ ∈ B, (fun H => ((fun p : Cond T => Γ ∈ p.book),H)) '' Γ.family δ

theorem jobs_small (B : Set (Promise T)) (h : B.Countable) (δ : I) :
    (jobs B δ).Countable :=
  h.biUnion (fun Γ _ => (Γ.small δ).image _)

theorem jobs_mono {B : Set (Promise T)} {t : Test (Cond T) ℕ} (m : t ∈ jobs B δ)
    {p q : Cond T} (l : q ≤ p) : t.1 p → t.1 q := by
  obtain ⟨Γ,_,_,_,rfl⟩ := mem_iUnion₂.mp m
  exact fun h => l.sub h

theorem available {B : Set (Promise T)} {t : Test (Cond T) ℕ} (m : t ∈ jobs B δ)
    {p : Cond T} (l : p.ht ≤ δ) (u : t.1 p) (s : Set ℕ) (d : s.Finite) :
    ∃ w ∈ t.2, Function.Injective w.node ∧ w.Avoids s ∧ w.Above (p.value δ) := by
  obtain ⟨Γ,_,H,j,rfl⟩ := mem_iUnion₂.mp m
  obtain ⟨w,z,a,b⟩ := p.lift l u j s d
  exact ⟨w,z,(Γ.shape _ _ j w z).2.2,a,b.2.2⟩

def reachDriver (ih : ∀ a < δ, Reach T a) (p : Cond T) (f : ℕ → Iio δ) :
    Driver (Cond T) ℕ where
  ready _ q := q.ht < δ ∧ q.book = p.book
  move n _ r := (f n).val ≤ r.ht
  cost q := q.value δ
  jobs := jobs p.book δ
  few := jobs_small _ p.count _
  monotone _ m _ _ l := jobs_mono m l
  available _ _ u _ m := available m u.1.le
  advance := by
    intro n q u s k
    have t := max_lt u.1 (f n).property
    obtain ⟨r,l,b,y,z⟩ := ih _ t q (le_max_left ..) δ t.le s k.finite k.room
    exact ⟨r,l,⟨b.trans_lt t,y.trans u.2⟩,(le_max_right ..).trans_eq b.symm,z⟩

theorem reaches (T : Ground) (δ : I) : Reach T δ := by
  induction δ using (wellFounded_lt (α := I)).induction with
  | h δ ih =>
    apply cover
    intro p l
    let _ : Nonempty (Iio δ) := ⟨⟨p.ht,l⟩⟩
    let _ : Countable (Iio δ) := Continuum.mu_initial δ
    obtain ⟨f,surj⟩ := exists_surjective_nat (Iio δ)
    let D := reachDriver ih p f
    let F := D.generate (p := p) (s := ∅) ⟨l,rfl⟩ finite_empty (by simp [Room])
    let G := F.finish (by
      intro n k e x
      have b : (F.run k).ht < δ := (F.a k).ready.1
      exact Cond.value_mono (F.downward e) b.le
        (fun h => ((Pattern.zero_le _).not_gt (b.trans_eq h)).elim))
    have high (a) (u : a < δ) : ∃ n, a ≤ (G.run n).ht := by
      obtain ⟨n,w⟩ := surj ⟨a,u⟩
      have k : (f n).val ≤ (G.run (n+1)).ht := G.move n
      exact ⟨n+1,by rwa [w] at k⟩
    have A : Coherent (range G.run) δ G.values :=
      chain_good G.downward (fun n => (G.ready n).1) high G.above
    have ok : completeAt T δ p.book G.values := by
      intro Γ m H j
      refine G.honors 0 ((fun q => Γ ∈ q.book),H)
        (mem_iUnion₂.mpr ⟨Γ,m,H,j,rfl⟩) ?_
      rw [G.first]
      exact m
    exact ⟨A.join p.book p.count (fun Γ m => (p.early Γ m).trans l.le) ok,
      A.join_le ⟨0,G.first⟩ subset_rfl,rfl,rfl⟩

end OmegaAD.Spec
