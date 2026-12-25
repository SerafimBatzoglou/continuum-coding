module

public import Continuum.ColumnReal
public import Continuum.Rank

/-!
# Small local certificates for omission

A position F is read only through its natural-number-to-κ links.
A certificate lists pairs of positions and decreasing labels. At each
non-losing position the certificate requests one source vertex and covers
every possible answer. Soundness uses foundation, so even malformed
positions and labels cannot refute a genuine copy. Completeness takes all
finite lists and uses the existing tree rank, shifted by one to allow
losing leaves.
-/

@[expose] public section
namespace Continuum.Language.Block
open Hereditary Cardinal Addresses Certificate

def Has (F : H) (i : ℕ) (a : Kappa) : Prop := Checks.Link mem F (nat i) (k a)

def Empty (F : H) : Prop := ∀ i a, ¬ Has F i a

def Next (F : H) (i : ℕ) (a : Kappa) (G : H) : Prop :=
  ∀ j b, Has G j b → Has F j b ∨ (j = i ∧ b = a)

def Conflict (diff : Kappa → Kappa → Prop) (F : H) : Prop :=
  ∃ i j a b, Has F i a ∧ Has F j b ∧ ((i ≠ j ∧ a = b) ∨ diff a b)

def Failure (edge : Triples ℕ) (low : Triples Kappa) (F : H) : Prop :=
  ∃ i j l a b c, Has F i a ∧ Has F j b ∧ Has F l c ∧ edge i j l ∧ ¬ low a b c

def Step (active : ℕ → Prop) (S F α : H) : Prop :=
  ∃ i, active i ∧ ∀ a, ∃ G β, Checks.Link mem S G β ∧ mem β α ∧ Next F i a G

def Tree (active : ℕ → Prop) (edge : Triples ℕ) (low : Triples Kappa)
    (diff : Kappa → Kappa → Prop) (S : H) : Prop :=
  (∃ F α, Checks.Link mem S F α ∧ Empty F) ∧
  ∀ p, mem p S → ∃ F α, Checks.Pair mem p F α ∧
    (Conflict diff F ∨ Failure edge low F ∨ Step active S F α)

variable {V : Type} (serial : V → ℕ) (pat : Triples V) (low : Triples Kappa) (color : Kappa → Mu)

def Active (i : ℕ) : Prop := ∃ x, serial x = i
def Edge (i j l : ℕ) : Prop := ∃ x y z, serial x = i ∧ serial y = j ∧ serial z = l ∧ pat x y z
def Diff (a b : Kappa) : Prop := color a ≠ color b

def Consistent (f : V → Kappa) (F : H) : Prop :=
  ∀ i a, Has F i a → ∃ x, serial x = i ∧ f x = a

theorem sound (inj : Function.Injective serial) (S : H)
    (cert : Tree (Active serial) (Edge serial pat) low (Diff color) S) :
    ¬ MonoCopy pat low color := by
  rintro ⟨f, hf, mono, good⟩
  have wf : WellFounded mem := InvImage.wf (fun x : H => x.val) ZFSet.mem_wf
  have none (α : H) : ∀ F, Checks.Link mem S F α → ¬ Consistent serial f F := by
    induction α using wf.induction with
    | h α ih =>
      rintro F ⟨p, hp, he⟩ ok
      obtain ⟨G, β, he', case⟩ := cert.2 p hp
      obtain ⟨rfl, rfl⟩ := pair_inj ((pair_eq he).symm.trans (pair_eq he'))
      rcases case with bad | bad | step
      · obtain ⟨i,j,a,b,hi,hj,con⟩ := bad
        obtain ⟨x,rfl,rfl⟩ := ok i a hi
        obtain ⟨y,rfl,rfl⟩ := ok j b hj
        exact con.elim (fun h => h.1 (congrArg _ (hf h.2))) (fun h => h (mono x y))
      · obtain ⟨i,j,l,a,b,c,hi,hj,hl,⟨x,y,z,rfl,rfl,rfl,hp⟩,bad⟩ := bad
        obtain ⟨x',hx,rfl⟩ := ok _ a hi
        obtain ⟨y',hy,rfl⟩ := ok _ b hj
        obtain ⟨z',hz,rfl⟩ := ok _ c hl
        obtain rfl := inj hx
        obtain rfl := inj hy
        obtain rfl := inj hz
        exact bad (good _ _ _ hp)
      · obtain ⟨i,⟨x,rfl⟩,all⟩ := step
        obtain ⟨G,β,link,smaller,sub⟩ := all (f x)
        apply ih β smaller G link
        intro j b hb
        rcases sub j b hb with old | ⟨rfl,rfl⟩
        · exact ok j b old
        · exact ⟨x,rfl,rfl⟩
  obtain ⟨F,α,root,empty⟩ := cert.1
  exact none α F root (fun i a h => (empty i a h).elim)


variable (e : ℕ ≃ V)

def OnList (s : List Kappa) (i : ℕ) (a : Kappa) : Prop :=
  ∃ j, ∃ h : j < s.length, serial (e j) = i ∧ s[j] = a

theorem positions : ∃ F : List Kappa → H,
    ∀ s i a, Has (F s) i a ↔ OnList serial e s i a := by
  have get (s) := Codec.natural.relation_onto (Codec.ordinal (le_refl (ℵ_ 2))) (OnList serial e s)
  choose F h using get
  exact ⟨F,fun s i a => iff_of_eq (congrFun (congrFun (h s) i) a)⟩

variable {serial e pat low color} {F : List Kappa → H}

theorem valid (inj : Function.Injective serial)
    (read : ∀ s i a, Has (F s) i a ↔ OnList serial e s i a)
    (s : List Kappa) (no : ¬ Conflict (Diff color) (F s))
    (nf : ¬ Failure (Edge serial pat) low (F s)) :
    Valid e pat low color s := by
  have atIndex (i : ℕ) (hi : i < s.length) : Has (F s) (serial (e i)) s[i] :=
    (read _ _ _).mpr ⟨i,hi,rfl,rfl⟩
  constructor
  · intro i j hi hj eq
    by_contra ne
    exact no ⟨_,_,_,_,atIndex i hi,atIndex j hj,
      Or.inl ⟨fun eq => ne (e.injective (inj eq)),eq⟩⟩
  · intro i j hi hj
    by_contra ne
    exact no ⟨_,_,_,_,atIndex i hi,atIndex j hj,Or.inr ne⟩
  · intro i j l hi hj hl edge
    by_contra bad
    exact nf ⟨_,_,_,_,_,_,atIndex i hi,atIndex j hj,atIndex l hl,
      ⟨_,_,_,rfl,rfl,rfl,edge⟩,bad⟩

theorem child (read : ∀ s i a, Has (F s) i a ↔ OnList serial e s i a)
    (s : List Kappa) (a : Kappa) :
    Next (F s) (serial (e s.length)) a (F (s ++ [a])) := by
  intro j b h
  obtain ⟨n,hn,rfl,rfl⟩ := (read _ _ _).mp h
  by_cases lt : n < s.length
  · exact Or.inl ((read _ _ _).mpr ⟨n,lt,rfl,(List.getElem_append_left lt).symm⟩)
  · have eq : n = s.length := by simp at hn; omega
    subst n
    exact Or.inr ⟨rfl,by simp⟩

theorem labels {o : Ordinal.{0}} (ho : o < (ℵ_ 3 : Cardinal.{0}).ord)
    (r : Node e pat low color → Ordinal.{0}) (small : ∀ x, r x < o)
    (dec : ∀ x y, Extends x y → r x < r y) :
    ∃ α : List Kappa → H, ∀ s, Valid e pat low color s → ∀ a, mem (α (s ++ [a])) (α s) := by
  classical
  have size (x) : (Order.succ (r x)).card ≤ ℵ_ 2 := by
    apply Order.lt_succ_iff.mp
    rw [succ_two]
    exact Cardinal.lt_ord.mp (lt_of_le_of_lt (Order.succ_le_of_lt (small x)) ho)
  refine ⟨fun s => if h : Valid e pat low color s then
    ord (Order.succ (r ⟨s,h⟩)) (size _) else nat 0, ?_⟩
  intro s hs a
  dsimp only
  rw [dite_eq_left hs]
  split
  next h =>
    apply mem_ord.mpr
    apply Order.succ_lt_succ
    apply dec
    exact ⟨by simp,fun _ hi _ => List.getElem_append_left hi⟩
  next =>
    apply mem_ord.mpr
    rw [Nat.cast_zero]
    exact Order.lt_succ_iff.mpr zero_le

theorem complete (e : ℕ ≃ V) (inj : Function.Injective serial)
    (no : ¬ MonoCopy pat low color) :
    ∃ S, Tree (Active serial) (Edge serial pat) low (Diff color) S := by
  obtain ⟨o,ho,r,small,dec⟩ := (no_copy_iff_ranked e).mp no
  obtain ⟨α,lt⟩ := labels ho r small dec
  obtain ⟨F,read⟩ := positions serial e
  have bound : #(List Kappa) ≤ ℵ_ 2 := by
    refine (mk_list_le_max Kappa).trans ?_
    unfold Kappa
    rw [mk_ord_toType, max_eq_right (aleph0_le_aleph _)]
  obtain ⟨S,points⟩ := collect (fun s => pair (F s) (α s)) bound
  have link (s) : Checks.Link mem S (F s) (α s) :=
    ⟨_, (points _).mpr ⟨s,rfl⟩,pair_valid _ _⟩
  refine ⟨S,⟨_,_,link [],?_⟩,?_⟩
  · intro i a h
    obtain ⟨j,hj,_⟩ := (read _ _ _).mp h
    simp at hj
  · intro p hp
    obtain ⟨s,rfl⟩ := (points _).mp hp
    refine ⟨_,_,pair_valid _ _,?_⟩
    apply or_iff_not_imp_left.mpr
    intro ok
    apply or_iff_not_imp_left.mpr
    intro nf
    have hs := valid inj read s ok nf
    exact ⟨_,⟨e s.length,rfl⟩,fun a =>
      ⟨_,_,link (s ++ [a]), lt s hs a, child read s a⟩⟩

theorem tree_iff (e : ℕ ≃ V) (inj : Function.Injective serial) :
    (∃ S, Tree (Active serial) (Edge serial pat) low (Diff color) S) ↔
      ¬ MonoCopy pat low color :=
  ⟨fun ⟨S,h⟩ => sound serial pat low color inj S h, complete e inj⟩

end Continuum.Language.Block
