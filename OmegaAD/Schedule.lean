import OmegaAD.Iteration

/-! Cofinal scheduling for arbitrary ground 2^aleph-one. -/
noncomputable section
namespace OmegaAD.FS
open Continuum Forcing Selection Set Cardinal Tree Value Iteration.ListName Preparation

abbrev Address := Node × Node
abbrev Entry := {s : Set Raw // #s ≤ ℵ₁}
abbrev Book := Address → Entry

theorem inf : ℵ₀ ≤ Forcing.Lambda := aleph0_lt_aleph_one.le.trans (cantor _).le

theorem node_size : #Node ≤ ℵ₁ :=
  prod aleph0_lt_aleph_one.le (mk_ord_toType _).le (mk_le_aleph0.trans aleph0_lt_aleph_one.le)

theorem addr_size : #Address ≤ ℵ₁ := prod aleph0_lt_aleph_one.le node_size node_size

theorem raw_size : #Raw ≤ Forcing.Lambda :=
  cohen inf (prod inf (mk_ord_toType _).le (node_size.trans (cantor _).le))
    (mk_le_aleph0.trans inf)

theorem stage_size (S : Rules) (A : Set J) : #(Stage S A) ≤ Forcing.Lambda :=
  (mk_le_of_injective Subtype.val_injective).trans raw_size

theorem book_size : #Book ≤ Forcing.Lambda := by
  rw [Book,mk_arrow,lift_id,lift_id]
  apply (power_le_power_right (Preparation.bounded inf lambda_pow raw_size)).trans
  exact (power_le_power_left (aleph0_pos.trans_le inf).ne' addr_size).trans_eq lambda_pow

def Cofinal (book : J → Book) := ∀ w : Book, ∀ a : J, ∃ b ≥ a, book b = w

theorem schedule : ∃ book : J → Book, Cofinal book := by
  classical
  obtain ⟨e⟩ : Nonempty ((Book × J) ↪ J) :=
    (le_def _ _).mp ((prod inf book_size (mk_ord_toType _).le).trans_eq (mk_ord_toType _).symm)
  let blank : Book := fun _ => ⟨∅,by rw [mk_eq_zero _]; exact zero_le⟩
  refine ⟨Function.extend e Prod.fst (fun _ => blank),?_⟩
  intro w a
  have ex : ∃ b, a ≤ e (w,b) := by
    by_contra! lt
    let f : J → Iio a := fun b => ⟨e (w,b),lt b⟩
    have inj : Function.Injective f := fun _ _ eq =>
      congrArg Prod.snd (e.injective (congrArg Subtype.val eq))
    exact (Index.small a).not_ge ((mk_ord_toType _).ge.trans (mk_le_of_injective inj))
  obtain ⟨b,hb⟩ := ex
  exact ⟨_,hb,e.injective.extend_apply _ _ _⟩

theorem small_bound {X : Type} (size : #X ≤ ℵ₁) (f : X → J) :
    ∃ i : J, ∀ x, f x < i := by
  by_contra! h
  have u : IsCofinal (range f) := by
    intro a
    obtain ⟨x,k⟩ := h a
    exact ⟨_,mem_range_self x,k⟩
  have k := ((Order.cof_le u).trans mk_range_le).trans size
  rw [Ordinal.cof_toType] at k
  exact (lt_cof_ord_power aleph0_lt_aleph_one.le
    (show (1 : Cardinal.{0}) < 2 from one_lt_two)).not_ge k

theorem book_bound (w : Book) : ∃ i : J, ∀ a, ∀ p ∈ (w a).val, dom p ⊆ Iio i := by
  have one (p : Raw) : ∃ b : J, dom p ⊆ Iio b := by
    let _ := (finite p).to_subtype
    obtain ⟨b,k⟩ := small_bound (mk_le_aleph0.trans aleph0_lt_aleph_one.le)
      (fun x : dom p => x.val)
    exact ⟨b,fun x m => k ⟨x,m⟩⟩
  choose b hb using one
  choose c hc using fun a => small_bound (w a).property (fun p : (w a).val => b p.val)
  obtain ⟨d,hd⟩ := small_bound addr_size c
  exact ⟨d,fun a p m _ v => lt_trans (show _ < b p from hb p v)
    ((hc a ⟨p,m⟩).trans (hd a))⟩

end OmegaAD.FS
