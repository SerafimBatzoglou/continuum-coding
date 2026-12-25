module

public import Continuum.HeightSet

/-! # The finite powers and tuple comparisons used in ordinal addressing -/

@[expose] public section
namespace Continuum.FiniteHeight.Tuple
open Language Cardinal Ordinal Packing
variable {height : ℕ}

variable {ρ : Cardinal.{0}} {X Y : Type} {Γ : Type 1} {C : Context height Γ}
variable (h : ρ ≤ base (height+1))

include h in
theorem sizeOfRank (i : Continuum.Index ρ) : (Continuum.Index.rank i).card ≤ base height :=
  Order.lt_succ_iff.mp (((Cardinal.lt_ord.mp (Continuum.Index.rank_lt i)).trans_le h).trans_eq
    (FiniteHeight.succ height).symm)

noncomputable def val (i : Continuum.Index ρ) := ord _ (sizeOfRank h i)

theorem val_inj : Function.Injective (val h) :=
  fun _ _ eq => Continuum.Index.rank_inj (toZFSet_injective (congrArg Subtype.val eq))

@[simp] theorem val_mem (i j : Continuum.Index ρ) : mem (val h i) (val h j) ↔ i < j := by
  simp only [val,mem_ord,Continuum.Index.rank_lt_rank]

include h in
theorem succSmall (i : Continuum.Index ρ) : (Order.succ (Continuum.Index.rank i)).card ≤ base height := by
  rw [Order.succ_eq_add_one,card_add,card_one]
  exact (add_le_add_left (sizeOfRank h i) 1).trans_eq (Cardinal.add_one_eq (aleph0_le_aleph _))

noncomputable def closed (i : Continuum.Index ρ) := ord _ (succSmall h i)

theorem closed_mem (i : Continuum.Index ρ) (x : V height) :
    mem x (closed h i) ↔ ∃ j, j ≤ i ∧ val h j = x := by
  constructor
  · intro m
    obtain ⟨a,lt,rfl⟩ := member_ord m
    have le := Order.lt_succ_iff.mp lt
    let j := Continuum.Index.ofOrd a (le.trans_lt (Continuum.Index.rank_lt i))
    have e : Continuum.Index.rank j = a := Continuum.Index.rank_ofOrd (le.trans_lt (Continuum.Index.rank_lt i))
    refine ⟨j,?_,Subtype.ext (congrArg toZFSet e)⟩
    exact le_of_not_gt fun gt => le.not_gt ((Continuum.Index.rank_lt_rank.mpr gt).trans_eq e)
  · rintro ⟨j,le,rfl⟩
    simp only [val,closed,mem_ord,Order.lt_succ_iff]
    exact le_of_not_gt fun gt => le.not_gt (Continuum.Index.rank_lt_rank.mp gt)

/-- The domain at i contains every tuple all of whose entries are at
most i. Comparisons apply to ordinals, tuple codes, or one of each. -/
structure Scheme (A : Block ρ X) where
  enc : X → V height
  inj : Function.Injective enc
  box : Continuum.Index ρ → V height
  member : ∀ i p, mem p (box i) ↔ ∃ x, A.peak x ≤ i ∧ enc x = p
  power : ∀ {Γ : Type 1} {C : Context height Γ} (i : Γ → Continuum.Index ρ),
    C.Term (fun γ => val h (i γ)) → C.Term (fun γ => box (i γ))
  lex : BRel height
  left : BRel height
  right : BRel height
  both : BRel height
  lex_ok : ∀ x y, lex.rel (enc x) (enc y) ↔ A.lex x y
  left_ok : ∀ x i, left.rel (enc x) (val h i) ↔ A.peak x < i
  right_ok : ∀ i x, right.rel (val h i) (enc x) ↔ i < A.peak x
  both_ok : ∀ x y, both.rel (enc x) (enc y) ↔ A.peak x < A.peak y

noncomputable def atom (inf : ℵ₀ ≤ ρ) : Scheme h (coord inf) where
  enc := val h
  inj := val_inj h
  box := closed h
  member := closed_mem h
  power _ t := t.successor fun _ _ => Context.Term.ord_succ _
  lex := BRel.lt
  left := BRel.lt
  right := BRel.lt
  both := BRel.lt
  lex_ok := val_mem h
  left_ok := val_mem h
  right_ok := val_mem h
  both_ok := val_mem h

namespace Scheme
variable {h} {A : Block ρ X} {B : Block ρ Y}

noncomputable def cube (A : Block ρ X) (enc : X → V height) (inj : Function.Injective enc)
    (h : ρ ≤ base (height+1)) (i : Continuum.Index ρ) : V height :=
  (Segment.ofMap (fun x : {x // A.peak x ≤ i} => enc x.val)
    (fun _ _ e => Subtype.ext (inj e))
    (Order.lt_succ_iff.mp (((A.small i).trans_le h).trans_eq (FiniteHeight.succ height).symm))).bound

theorem cube_mem (A : Block ρ X) (enc : X → V height) (inj : Function.Injective enc)
    (h : ρ ≤ base (height+1)) (i : Continuum.Index ρ) (p : V height) :
    mem p (cube A enc inj h i) ↔ ∃ x, A.peak x ≤ i ∧ enc x = p := by
  unfold cube
  rw [Segment.member]
  exact ⟨fun ⟨x,e⟩ => ⟨x.val,x.property,e⟩,fun ⟨x,le,e⟩ => ⟨⟨x,le⟩,e⟩⟩

noncomputable def cons (t : Scheme h A) : Scheme h ((coord A.inf).pair A) := by
  let enc := fun x : Continuum.Index ρ × X => pair (val h x.1) (t.enc x.2)
  have inj : Function.Injective enc := fun _ _ e =>
    Prod.ext (val_inj h (pair_inj e).1) (t.inj (pair_inj e).2)
  let D := (coord A.inf).pair A
  let first := BRel.lt.left.fst.or t.right.left.snd
  let second := t.left.right.fst.or t.both.right.snd
  refine {
    enc := enc
    inj := inj
    box := cube D enc inj h
    member := cube_mem D enc inj h
    power := ?_
    lex := BRel.lt.lex t.lex
    left := BRel.lt.left.and t.left.right
    right := BRel.lt.fst.or t.right.snd
    both := first.and second
    lex_ok := ?_
    left_ok := ?_
    right_ok := ?_
    both_ok := ?_ }
  · intro Γ C i u
    apply ((atom h A.inf).power i u).product (t.power i u)
    intro γ p
    rw [cube_mem]
    constructor
    · rintro ⟨⟨x,y⟩,le,rfl⟩
      exact ⟨_,(closed_mem h _ _).mpr ⟨x,(max_le_iff.mp le).1,rfl⟩,
        _,(t.member _ _).mpr ⟨y,(max_le_iff.mp le).2,rfl⟩,rfl⟩
    · rintro ⟨x,hx,y,hy,rfl⟩
      obtain ⟨u,hu,rfl⟩ := (closed_mem h _ _).mp hx
      obtain ⟨v,hv,rfl⟩ := (t.member _ _).mp hy
      exact ⟨(u,v),max_le hu hv,rfl⟩
  · rintro ⟨x,u⟩ ⟨y,v⟩
    simp only [enc,BRel.lex_pair,t.lex_ok,(val_inj h).eq_iff]
    change mem (val h x) (val h y) ∨ _ ↔ Prod.Lex _ _ (x,u) (y,v)
    rw [val_mem,Prod.lex_def]
    rfl
  · rintro ⟨x,u⟩ i
    change (BRel.lt.left.rel (pair _ _) _ ∧ t.left.right.rel (pair _ _) _) ↔
      max x (A.peak u) < i
    rw [BRel.left_pair,BRel.right_pair,t.left_ok,max_lt_iff]
    exact and_congr (val_mem h _ _) Iff.rfl
  · rintro i ⟨x,u⟩
    change (BRel.lt.fst.rel _ (pair _ _) ∨ t.right.snd.rel _ (pair _ _)) ↔
      i < max x (A.peak u)
    rw [BRel.fst_pair,BRel.snd_pair,t.right_ok,lt_max_iff]
    exact or_congr (val_mem h _ _) Iff.rfl
  · rintro ⟨x,u⟩ ⟨y,v⟩
    change ((_ ∨ _) ∧ (_ ∨ _)) ↔ max x (A.peak u) < max y (A.peak v)
    rw [max_lt_iff]
    simp only [enc,BRel.fst_pair,BRel.snd_pair,BRel.left_pair,BRel.right_pair,
      t.right_ok,t.left_ok,t.both_ok,lt_max_iff]
    exact and_congr (or_congr (val_mem h _ _) Iff.rfl) Iff.rfl

end Scheme
end Continuum.FiniteHeight.Tuple
