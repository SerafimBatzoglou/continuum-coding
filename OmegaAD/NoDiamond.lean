import OmegaAD.DiamondPrep

/-! The ground guesses used to prove stationarity are not a diamond
sequence for the ccc extension. Even a new such sequence is impossible. -/
noncomputable section
namespace OmegaAD.Model
open Continuum Value Cardinal Set SmallName StationaryName Forcing
open Moore.Common (hits hits_iff diamondValue stationarity)
variable {P : Type} [Preorder P] [Nonempty P]

theorem wide_fiber (f : FS.J → I) :
    ∃ a, ℵ₁ ≤ #{i | f i = a} := by
  by_contra! h
  let g (a : I) : {i | f i = a} ↪ ℕ :=
    Classical.choice ((le_def _ _).mp ((lt_aleph_one_iff.mp (h a)).trans_eq mk_nat.symm))
  let k (a : I) (x : FS.J) := if t : f x = a then g a ⟨x,t⟩ else 0
  let j (i : FS.J) : I × ℕ := (f i,k (f i) i)
  have inj : Function.Injective j := by
    intro x y t
    obtain ⟨a,b⟩ := Prod.mk.inj t
    change k (f x) x = k (f y) y at b
    rw [a] at b
    have z : g (f y) ⟨x,a⟩ = g (f y) ⟨y,rfl⟩ := by simpa [k,a] using b
    exact congrArg Subtype.val ((g _).injective z)
  exact (cantor (ℵ₁ : Cardinal.{0})).not_ge
    ((mk_ord_toType _).ge.trans ((mk_le_of_injective inj).trans FS.node_size))

theorem ground_hit (p : P) (b : I) (Y : Forcing.Name P) (s : (stationarity Y).atCond p) :
    ∃ q ≤ p, ∃ a > b, (Y a).atCond q := by
  have _ := regular_mu.no_max
  rw [stationarity,Coordinates.existsRel_eq,compl_iSup] at s
  have h := (all_at ..).mp s (check P (Ioi b))
  rw [compl_inf,compl_compl,imp_at] at h
  obtain ⟨q,k,i,u,v⟩ := (some_at ..).mp
    (h p le_rfl ((FiniteHeight.Raised.club_iff _).mpr
      (StationaryName.ground (isClub_Ioi b) p))) p le_rfl
  exact ⟨q,k,i,v,u⟩

theorem no_diamond (cc : ChainCondition ℵ₁ P) (low : FS.ManyReals P) :
    diamondValue P = ⊥ := by
  obtain ⟨F,d⟩ := low
  obtain ⟨b,v⟩ := smallBound (mk_nat.trans_lt aleph0_lt_aleph_one) nat
  let G (i : FS.J) := Function.extend nat (F i) (fun _ => ⊥)
  have e (i n) : G i (nat n) = F i n := nat.injective.extend_apply _ _ _
  unfold diamondValue
  dsimp only
  rw [Coordinates.binary_eq]
  apply bot_unique
  apply iSup_le
  intro D p hp
  rw [Coordinates.existsRel_eq,compl_iSup] at hp
  have meet (i : FS.J) : ∃ q ≤ p, ∃ a > b, (hits D (G i) a).atCond q := by
    apply ground_hit
    have g := (all_at ..).mp hp (G i)
    rwa [compl_compl] at g
  choose q _ f l u using meet
  obtain ⟨a,big⟩ := wide_fiber f
  obtain ⟨i,j,n,r,t,w⟩ := cc.many (fun i : {i | f i = a} => q i.val) big
  have m (k : {i | f i = a}) (s : P) (y : s ≤ q k.val) (x : ℕ) :
      (D a (nat x)).atCond s ↔ (F k.val x).atCond s := by
    have z := ((hits_iff ..).mp (u k.val) (nat x) s y).trans
      (and_iff_left ((v x).trans (l k.val)))
    rw [show f k.val = a from k.property,e] at z
    exact z
  have z : (⨅ x, bi (F i.val x) (F j.val x)).atCond r := (all_at ..).mpr fun x =>
    bi_at.mpr fun s y => (m i s (y.trans t) x).symm.trans (m j s (y.trans w) x)
  rw [d _ _ (fun h => n (Subtype.ext h))] at z
  exact z

end OmegaAD.Model
