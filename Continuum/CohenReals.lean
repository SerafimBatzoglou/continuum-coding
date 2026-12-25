module

public import Continuum.ChainPreservation
public import Continuum.Challenge

/-! # Dense separation for the independent family of Cohen reals -/

@[expose] public section
namespace Continuum.Cohen
open Cardinal Set
variable {I J V A : Type}

theorem assign (p : Cohen V A) (x : V) (a : A) (free : x ∉ p.supp) :
    ∃ q ≤ p, q.val x = some a ∧ ∀ y, y ≠ x → q.val y = p.val y := by
  classical
  let q : Cohen V A := {
    val := Function.update p.val x (some a)
    fin := (p.fin.insert x).subset fun y hy => by
      by_cases e : y = x
      · exact Or.inl e
      · exact Or.inr (by simpa [e] using hy) }
  refine ⟨q,?_,Function.update_self ..,fun _ ne => Function.update_of_ne ne ..⟩
  intro y hy
  exact Function.update_of_ne (fun e : y = x => free (e ▸ hy)) ..

abbrev AddReals (I : Type) := Cohen (I × ℕ) Bool

theorem separate (p : AddReals I) (a b : I) (ne : a ≠ b) :
    ∃ q ≤ p, ∃ n, q.val (a,n) = some true ∧ q.val (b,n) = some false := by
  obtain ⟨n,hn⟩ := (p.fin.image Prod.snd).exists_notMem
  have fresh (i : I) : (i,n) ∉ p.supp := fun h => hn ⟨(i,n),h,rfl⟩
  obtain ⟨q,l,t,eq⟩ := p.assign (a,n) true (fresh a)
  have free : (b,n) ∉ q.supp := by
    intro h
    apply fresh b
    change p.val (b,n) ≠ none
    rw [← eq _ (by simp [ne.symm])]
    exact h
  obtain ⟨r,k,f,e⟩ := q.assign (b,n) false free
  exact ⟨r,k.trans l,n,(e _ (by simp [ne])).trans t,f⟩

def Separated (p : J → AddReals I) : Prop :=
  ∀ a b, a ≠ b → ∃ j n, (p j).val (a,n) = some true ∧ (p j).val (b,n) = some false

def real (p : J → AddReals I) (a : I) : RealCode :=
  {n | ∃ j, (p j).val (a,n) = some true}

theorem injective_real (p : J → AddReals I) (dir : Directed (· ≥ ·) p)
    (meets : Separated p) : Function.Injective (real p) := by
  intro a b eq
  by_contra ne
  obtain ⟨j,n,t,f⟩ := meets a b ne
  have ha : n ∈ real p a := ⟨j,t⟩
  rw [eq] at ha
  obtain ⟨k,s⟩ := ha
  obtain ⟨m,u,v⟩ := dir j k
  have hm := (show p m ≤ p j from u) (b,n) (by simp [supp,f])
  have hn := (show p m ≤ p k from v) (b,n) (by simp [supp,s])
  exact Bool.false_ne_true (Option.some.inj ((hm.trans f).symm.trans (hn.trans s)))

theorem size (p : J → AddReals Lambda) (dir : Directed (· ≥ ·) p) (meets : Separated p) :
    (ℵ_ 3 : Cardinal.{0}) ≤ 𝔠 := by
  have le := mk_le_of_injective (injective_real p dir meets)
  unfold Lambda RealCode at le
  rwa [mk_ord_toType,mk_set_nat] at le

end Continuum.Cohen
