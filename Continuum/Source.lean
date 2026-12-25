module

public import Continuum.Block

/-! # Natural-number labels for the source hypergraph of §3 -/

@[expose] public section
namespace Continuum.Language.Source
open Block

def label (n p : ℕ) := Cantor.pair n p + 2

variable (t : Seq)
abbrev V := Hub (spine t).Point

def serial : V t → ℕ
  | .c => 0
  | .d => 1
  | .node x => label x.1 x.2.val

theorem injective : Function.Injective (serial t) := by
  intro x y he
  cases x <;> cases y <;> simp [serial,label] at he ⊢
  rename_i x y
  obtain ⟨n,p⟩ := x
  obtain ⟨m,q⟩ := y
  obtain ⟨rfl,h⟩ := Cantor.inj he
  exact congrArg (Sigma.mk n) (Fin.ext h)

def Point (i : ℕ) := ∃ n p, p < (spine t).len n ∧ label n p = i

theorem active_iff (i : ℕ) :
    Active (serial t) i ↔ i = 0 ∨ i = 1 ∨ Point t i := by
  constructor
  · rintro ⟨x,rfl⟩
    cases x with
    | c => exact .inl rfl
    | d => exact .inr (.inl rfl)
    | node x => exact .inr (.inr ⟨_,_,x.2.isLt,rfl⟩)
  · rintro (rfl | rfl | ⟨n,p,h,rfl⟩)
    · exact ⟨.c,rfl⟩
    · exact ⟨.d,rfl⟩
    · exact ⟨.node ⟨n,p,h⟩,rfl⟩

def Around (i j : ℕ) : Prop :=
  ∃ n p, p < (spine t).len n ∧ label n p = i ∧
    ((p+1 < (spine t).len n ∧ label n (p+1) = j) ∨
     (p+1 = (spine t).len n ∧ label n 0 = j))

def Along (i j : ℕ) : Prop := ∃ n, label n 0 = i ∧ label (n+1) 0 = j

def Adj (i j : ℕ) : Prop := Around t i j ∨ Around t j i ∨ Along i j ∨ Along j i

theorem step_val (n) (p : Fin ((spine t).len n)) :
    (p + 1).val = if p.val + 1 < (spine t).len n then p.val + 1 else 0 := by
  have h := (spine t).len_ge n
  have w := p.isLt
  rw [Fin.val_add,Fin.val_one', Nat.mod_eq_of_lt (show 1 < (spine t).len n by omega)]
  split
  next l => exact Nat.mod_eq_of_lt l
  next l => rw [show p.val+1 = (spine t).len n by omega, Nat.mod_self]

theorem around_iff (i j : ℕ) :
    Around t i j ↔ ∃ x : (spine t).Point, serial t (.node x) = i ∧
      serial t (.node ((spine t).step x)) = j := by
  constructor
  · rintro ⟨n,p,h,rfl,r⟩
    refine ⟨⟨n,p,h⟩,rfl,?_⟩
    change label n ((⟨p,h⟩ : Fin ((spine t).len n)) + 1).val = j
    simp only [step_val]
    rcases r with ⟨lt,rfl⟩ | ⟨eq,rfl⟩
    · rw [ite_eq_left lt]
    · rw [ite_eq_right (not_lt_of_ge eq.ge)]
  · rintro ⟨⟨n,p⟩,rfl,rfl⟩
    refine ⟨n,p.val,p.isLt,rfl,?_⟩
    simp only [serial,Forest.step,step_val]
    have := p.isLt
    split
    · exact Or.inl ⟨by omega,rfl⟩
    · exact Or.inr ⟨by omega,rfl⟩

theorem adj_iff (i j : ℕ) :
    Adj t i j ↔ ∃ x y : (spine t).Point, serial t (.node x) = i ∧
      serial t (.node y) = j ∧ (spine t).Adj x y := by
  unfold Adj Along
  rw [around_iff,around_iff]
  constructor
  · rintro (⟨x,rfl,rfl⟩ | ⟨x,rfl,rfl⟩ | ⟨n,rfl,rfl⟩ | ⟨n,rfl,rfl⟩)
    · exact ⟨_,_,rfl,rfl,Or.inl rfl⟩
    · exact ⟨_,_,rfl,rfl,Or.inr (Or.inl rfl)⟩
    · exact ⟨(spine t).root n,(spine t).root (n+1),rfl,rfl,
        Or.inr (Or.inr ⟨rfl,rfl,Or.inl rfl⟩)⟩
    · exact ⟨(spine t).root (n+1),(spine t).root n,rfl,rfl,
        Or.inr (Or.inr ⟨rfl,rfl,Or.inr rfl⟩)⟩
  · rintro ⟨x,y,rfl,rfl,h⟩
    rcases h with rfl | rfl | ⟨hx,hy,r⟩
    · exact Or.inl ⟨_,rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨_,rfl,rfl⟩)
    · right; right
      rw [hx,hy]
      change y.1 = x.1 + 1 ∨ x.1 = y.1 + 1 at r
      rcases r with e | e
      · exact Or.inl ⟨x.1,rfl,by rw [e]; rfl⟩
      · exact Or.inr ⟨y.1,rfl,by rw [e]; rfl⟩


def Rule (i j l : ℕ) : Prop :=
  Active (serial t) i ∧ Active (serial t) j ∧ Active (serial t) l ∧ Distinct i j l ∧
  (i = 0 ∨ j = 0 ∨ l = 0 ∨
    (i = 1 ∧ Adj t j l) ∨ (j = 1 ∧ Adj t i l) ∨ (l = 1 ∧ Adj t i j))

theorem edge_iff (i j l : ℕ) : Edge (serial t) (pattern t) i j l ↔ Rule t i j l := by
  have adj {x y} (h : (spine t).Adj x y) :
      Adj t (serial t (.node x)) (serial t (.node y)) :=
    (adj_iff t _ _).mpr ⟨x,y,rfl,rfl,h⟩
  constructor
  · rintro ⟨x,y,z,rfl,rfl,rfl,⟨a,b,c⟩,h⟩
    refine ⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩,
      ⟨(injective t).ne a,(injective t).ne b,(injective t).ne c⟩,?_⟩
    rcases h with rfl | rfl | rfl | h
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · right; right; right
      cases x <;> cases y <;> cases z <;> simp only [Hub.link] at h
      · exact .inl ⟨rfl,adj h⟩
      · exact .inr (.inl ⟨rfl,adj h⟩)
      · exact .inr (.inr ⟨rfl,adj h⟩)
  · rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩,⟨a,b,c⟩,h⟩
    refine ⟨x,y,z,rfl,rfl,rfl,⟨mt (congrArg _) a,mt (congrArg _) b,mt (congrArg _) c⟩,?_⟩
    have eq {u : V t} {v : V t} (e : serial t u = serial t v) := injective t e
    have hub {u : V t} (e : serial t u = 1) : u = .d := eq (v := .d) e
    have nodes {u v : V t} (e : Adj t (serial t u) (serial t v)) :
        ∃ x y, u = .node x ∧ v = .node y ∧ (spine t).Adj x y := by
      obtain ⟨x,y,hx,hy,g⟩ := (adj_iff t _ _).mp e
      exact ⟨_,_,(eq hx).symm,(eq hy).symm,g⟩
    rcases h with h | h | h | ⟨d,h⟩ | ⟨d,h⟩ | ⟨d,h⟩
    · exact .inl (eq (v := .c) h)
    · exact .inr (.inl (eq (v := .c) h))
    · exact .inr (.inr (.inl (eq (v := .c) h)))
    all_goals
      obtain ⟨u,v,rfl,rfl,g⟩ := nodes h
      rw [hub d]
      exact .inr (.inr (.inr g))

end Continuum.Language.Source
