import OmegaAD.Adjustments

/-! One countable partial-function order for diamond. It uses a μ-valued
code at each place instead of putting an initial segment directly in the
condition. The final row can be guessed at every fresh limit. -/
noncomputable section
namespace OmegaAD.Prepare
open Continuum Cardinal Preparation Forcing Value
open Moore.Common (powerSetSize diamondValue)

abbrev Guess := Moore.Iteration.Ground.Add.Poset ℵ₁
local instance inhabited : Nonempty Guess :=
  ⟨A.make ∅ Set.countable_empty (fun _ => Classical.choice mu_nonempty)⟩

theorem code_size (ch : CH) : #Guess ≤ ℵ₁ := by
  apply Moore.Iteration.Ground.Add.size le_rfl
  rw [← ch,← power_mul,mul_eq_self le_rfl]

structure Guessed : Prop where
  size : #Guess ≤ ℵ₁
  closure : ShortClosed ℵ₁ Guess
  cards : Uncollapsed Guess
  old : Neutral.Adjust.Old Guess ℵ₁
  large : Retained Guess
  stays : ∀ δ, δ.IsInaccessible → Below Guess δ
  ch : powerSetSize Guess ℵ₀ ℵ₁ = ⊤
  power : powerSetSize Guess ℵ₁ Forcing.Lambda = ⊤
  diamond : Moore.Iteration.Ground.Add.Diamond Guess
  value : diamondValue Guess = ⊤

theorem guess (ch : CH) : Guessed := by
  have size := code_size ch
  have cc : ChainCondition (ℵ_ 2) Guess := Moore.Iteration.Ground.Add.chain ch
  have c : ChainCondition (Order.succ ℵ₁) Guess := by rwa [succ_mu]
  have up := Forcing.enumerate c
    (DenseSize.of_size (size.trans (cantor (ℵ₁ : Cardinal.{0})).le))
  have low : Moore.Iteration.Ground.Add.Diamond Guess :=
    Moore.Iteration.Ground.Add.diamond (nat 0) ch
  exact ⟨size,A.shortClosed,Moore.Iteration.Ground.uncollapsed A.shortClosed cc,
    Neutral.Adjust.old regular_mu A.shortClosed,
    retained (fun _ d => size.trans_lt (omega_lt d)),
    fun _ d => stays d (size.trans_lt (omega_lt d)),
    Moore.Common.ch_value (Moore.Iteration.Ground.Add.ch_in ch),
    Model.old_power up le_rfl,low,Moore.Common.diamond_value low⟩

theorem read_guess (g : Moore.Iteration.Ground.Add.Diamond Unit) : ∃ D, Diamond D := by
  obtain ⟨D,h⟩ := Moore.Common.diamond_stationary g
  refine ⟨fun i => {j | (D i j).atCond ()},?_⟩
  intro X C hc
  obtain ⟨_,_,i,hit,hi⟩ := (some_at ..).mp
    (h (check Unit X) () () le_rfl _ (StationaryName.ground hc ())) () le_rfl
  exact ⟨i,hi,fun j l => (Moore.Common.hits_iff ..).mp hit j () le_rfl |>.trans
    (and_iff_left l)⟩

end OmegaAD.Prepare
