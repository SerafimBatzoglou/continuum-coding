import OmegaAD.Coordinates
import OmegaAD.BooleanSize

/-! Extract the common enumeration in the ground, avoiding any CH oracle. -/
noncomputable section
namespace OmegaAD
open Set Cardinal Continuum

structure Segment where
  height : I
  bits : Bits
  domain : ∀ j ∈ bits, j < height

def cut (z : Bits) (a : I) : Segment :=
  ⟨a,z ∩ Iio a, fun _ h => h.2⟩

theorem cut_eq {x : Segment} {a : I} {z : Bits} :
    x = cut z a ↔ x.height = a ∧ Agrees a x.bits z := by
  constructor
  · rintro rfl
    exact ⟨rfl,fun j l => ⟨fun h => h.1,fun h => ⟨h,l⟩⟩⟩
  · obtain ⟨h,b,d⟩ := x
    rintro ⟨rfl,g⟩
    change Agrees h b z at g
    have be : b = z ∩ Iio h := Set.ext fun j =>
      ⟨fun p => ⟨(g j (d j p)).mp p,d j p⟩,fun p => (g j p.2).mpr p.1⟩
    subst b
    rfl

theorem Diamond.enumeration {D : I → Bits} (h : Diamond D) :
    Nonempty (I ≃ Segment) := by
  let _ := regular_mu.no_max
  have reads (x : Segment) : ∃ i, x = cut (D i) x.height := by
    obtain ⟨i,hi,hg⟩ := h x.bits _ (isClub_Ioi x.height)
    exact ⟨i,cut_eq.mpr ⟨rfl,fun j l => (hg j (l.trans hi)).symm⟩⟩
  choose f hf using reads
  have inj : Function.Injective (fun x : Segment => ix x.height (f x)) := by
    intro x y e
    obtain ⟨a,b⟩ := ix_inj e
    exact (hf x).trans (by rw [a,b]; exact (hf y).symm)
  have back : Function.Injective (cut ∅) := fun _ _ e => congrArg Segment.height e
  exact Cardinal.eq.mp (le_antisymm (mk_le_of_injective back) (mk_le_of_injective inj))

def dictionary (s : I ≃ Segment) (D : I → Bits) : Table where
  len i a := (s i).height = a
  word i := (s i).bits
  guess := D

theorem single_dict (s : I ≃ Segment) (D : I → Bits) : (dictionary s D).Single :=
  fun _ _ _ _ e f => s.injective ((cut_eq.mpr e).trans (cut_eq.mpr f).symm)

theorem cover_dict (s : I ≃ Segment) (D : I → Bits) (z : Bits) :
    (dictionary s D).Covers z :=
  fun a => ⟨s.symm (cut z a),cut_eq.mp (s.apply_symm_apply _)⟩

theorem dictionary_exists {D : I → Bits} (h : Diamond D) :
    ∃ e : Table, e.guess = D ∧ e.Single ∧ (∀ z, e.Covers z) ∧
      ∀ i, ∃! a, e.len i a := by
  obtain ⟨s⟩ := h.enumeration
  exact ⟨dictionary s D,rfl,single_dict s D,cover_dict s D,
    fun i => ⟨(s i).height,rfl,fun _ e => Eq.symm e⟩⟩

theorem fixed_inj {e : Table} (covers : ∀ z, e.Covers z)
    (C : Bits) (on : Bool) : Function.Injective (fun b => coords.Build on e (Tracks C b)) := by
  intro a b h
  apply tracks_inj C
  have r := congrArg coords.read h
  rwa [Layout.read_build (covers _),Layout.read_build (covers _)] at r

namespace Forcing
open StationaryName Preparation

theorem full_tracks {P : Type} [Preorder P] {F : Name P → Value P} {e : Table} {on : Bool}
    {C : Bits} (cc : ChainCondition (Order.succ ℵ₁) P) (size : DenseSize Lambda P)
    (covers : ∀ z, e.Covers z)
    (realizes : ∀ b, F (check P (coords.Build on e (Tracks C b))) = ⊤) : Full F :=
  full_of_ground (count_names cc size) _ (fixed_inj covers C on) realizes

theorem ground_tracks_stationary {P : Type} [Preorder P] {e : Table} (pres : Preserves P)
    (g : Diamond e.guess) (C b : Bits) :
    Stat (check P (coords.Build true e (Tracks C b))) = ⊤ :=
  check_stat pres (guessed g _)
end Forcing
end OmegaAD
